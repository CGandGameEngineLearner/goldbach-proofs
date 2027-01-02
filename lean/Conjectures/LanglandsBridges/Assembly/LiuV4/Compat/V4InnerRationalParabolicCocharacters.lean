-- Adapted from the community proof Conjectures.LanglandsBridges.V4InnerRationalParabolicCocharacters in this repository.
-- Source revision 8fa8704ccaa999656a23ab15358d4ac9da0cd956, original Git blob 3f10ac4c46b2ce34049383d2befb3025e7dc4a8f.
-- Import paths point to the compatible assembly copies. C3 is named PinOnlyC3 to avoid a declaration collision.
import Mathlib
import Conjectures.LanglandsBridges.Assembly.LiuV4.Compat.V4RationalParabolicRadicalConjugacy
import Conjectures.LanglandsBridges.Assembly.LiuV4.Compat.V4InnerRationalParabolicCocharacters.Alg
import Conjectures.LanglandsBridges.Assembly.LiuV4.Compat.V4InnerRationalParabolicCocharacters.Parabolic
import Conjectures.LanglandsBridges.Assembly.LiuV4.Compat.V4InnerRationalParabolicCocharacters.Classify
import Conjectures.LanglandsBridges.Assembly.LiuV4.Compat.V4InnerRationalParabolicCocharacters.StdClassify
import Conjectures.LanglandsBridges.Assembly.LiuV4.Compat.V4InnerRationalParabolicCocharacters.Descent

theorem Conjectures.LanglandsBridges.V4InnerRationalParabolicCocharacters : (by
  classical
  exact
    ∀ (p:ℕ) [Fact p.Prime] (F:Type) [Field F]
      [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F],
    let B:=AlgebraicClosure F
    let Γ:=B ≃ₐ[F] B
    let M:=fun (R:Type) (s:ℕ)=>Matrix (Fin s) (Fin s) R
    let Z:=fun s:ℕ=>Bool × Fin s × Fin s
    let coord:=fun {R:Type} {s:ℕ} (a b:M R s) (i:Z s) =>
      if i.1 then a i.2.1 i.2.2 else b i.2.1 i.2.2
    let pt:=fun {s:ℕ} (x:(M B s)ˣ)=>coord x.val x.inv
    ∀ r:ℕ,
    let J:=Fin r
    let X:=J→ ℤ
    let pair:=fun a b:X=>∑ i,a i * b i
    ∀ (D:Finset (X × X)) (h:X) (α β:Γ →* (X ≃ₗ[ℤ] X)),
    (∀ d∈D,pair d.1 d.2=2) →
    (∀ d∈D,∀ e∈D,(d.1=e.1 ∨ d.2=e.2) → d=e) →
    (∀ d∈D,∀ e∈D,
      (e.1 - pair e.1 d.2 • d.1,e.2 - pair d.1 e.2 • d.2)∈D) →
    (∀ d∈D,∀ e∈D,e.1 ≠ (2:ℤ) • d.1 ∧ e.2 ≠ (2:ℤ) • d.2) →
    (∀ d∈D,pair d.1 h≠0) →
    (∀ g:Γ,∀ x y:X,pair (α g x) (β g y)=pair x y) →
    (∀ g:Γ,∀ d∈D,(α g d.1,β g d.2)∈D) →
    (∀ g:Γ,β g h=h) →
    Set.Finite (Set.range α) → IsOpen (α.ker:Set Γ) →
    let ev:=fun {R:Type} [Field R] (t:J→ Rˣ) (x:X)=>∏ i,t i ^ x i
    let T:=fun {R:Type} [Field R] {s:ℕ} (w:Fin s→ X) (t:J→ Rˣ) =>
      Matrix.diagonal fun i=>(ev t (w i)).val
    let pin:=fun {R:Type} [Field R] {s:ℕ} (H:Subgroup (M R s)ˣ) (m:Fin s→ X) a (t:M R s)=>t≠0 ∧
      (∀ i j,t i j≠0→ m i - m j=a) ∧
      ∀ f:MvPolynomial (Z s) R,(∀ x∈H,MvPolynomial.eval (coord x.val x.inv) f=0) →
        (MvPolynomial.eval₂ (Polynomial.C:R →+* Polynomial R)
          (fun i=>Polynomial.C (coord (1:M R s) 1 i) +
          (Polynomial.X:Polynomial R) * Polynomial.C (coord t (-t) i)) f).coeff 1=0
    let model:=fun {R:Type} [Field R] {s:ℕ} (G:Subgroup (M R s)ˣ)
        (w:Fin s→ X) (D:Finset (X × X)) =>
      let van:=fun f:MvPolynomial (Z s) R =>
        ∀ g∈G,MvPolynomial.eval (coord g.val g.inv) f=0
      let root:=fun a:X=>a≠0∧∃ A,pin G w a A
      (∀ f h,van (f*h)→ van f∨van h) ∧
      (∀ g:(M R s)ˣ,(∀ f,van f→ MvPolynomial.eval (coord g.val g.inv) f=0)→ g∈G) ∧
      (∀ N:Subgroup G,N.Normal→ (∀ g∈N,(g.val.val-1)^s=0)→ N=⊥) ∧
      (∀ a:X,∃ e:Fin s→ ℤ,∀ j,a j=∑ i,e i * w i j) ∧
      (∀ t:(J→ Rˣ),∃ g∈G,g.val=T w t) ∧
      (∀ g∈G,(∀ t:(J→ Rˣ),Commute g.val (T w t))→ ∃ t,g.val=T w t) ∧
      (∀ a b:X,(a,b)∈D↔(root a∧pair a b=2 ∧
        ∃ g∈G,∀ t:(J→ Rˣ),g.val * T w t * g.inv =
          T w (fun i=>t i / ev t a ^ b i)))
    let pos:=D.filter fun d=>0 < pair d.1 h
    let simple:=fun d:X × X=>d∈pos∧∀ a∈pos,∀ b∈pos,d.1≠a.1 + b.1
    ∀ (n:ℕ) (w:Fin n→X) (G:Subgroup (M B n)ˣ) (σ:Γ →* Equiv.Perm (Fin n)),
    0 < n → model G w D →
    (∃ S:Set (MvPolynomial (Z n) ℤ),∀ x,x∈G↔
      ∀ f∈S,MvPolynomial.eval₂ (Int.castRingHom B) (pt x) f=0) →
    (∀ g i,w (σ g i)=α g (w i)) → (∀ g,σ g=1↔α g=1) →
    (∀ g,∀ x∈G,∃ y∈G,∀ i j,y.val (σ g i) (σ g j)=x.val i j) →
    (∀ d,simple d→∀ t,pin G w d.1 t→∀ g,α g d.1=d.1→∀ i j,t (σ g i) (σ g j)=t i j) →
    let deg:=fun (b:X) i=>pair (w i) b
    let P:=fun (e:Fin n→ℤ) (x:M B n)=>∀ i j,e i < e j → x i j=0
    let U:=fun (e:Fin n→ℤ) (x:M B n)=>∀ i j,e i ≤ e j → x i j=(1:M B n) i j
    let act:=fun (g:Γ) (x:M B n)=>Matrix.of fun i j=>g (x (σ g⁻¹ i) (σ g⁻¹ j))
    ∀ d:Γ→G,
    let tw:=fun g x=>(d g).val.val * act g x * (d g).val.inv
    let sep:=fun x:M B n=>∀ i j,IsSeparable F (x i j)
    IsLocallyConstant d →
    (∀ g,∀ x∈G,sep x.val → sep (tw g x.val)) →
    (∀ g k,∀ x∈G,tw (g*k) x.val=tw g (tw k x.val)) →
    let zero:=fun (H:Subgroup (M B n)ˣ) (f:MvPolynomial (Z n) B)=>∀ x∈H,MvPolynomial.eval (pt x) f=0
    let closed:=fun H:Subgroup (M B n)ˣ=>∀ x:(M B n)ˣ,(∀ f,zero H f → MvPolynomial.eval (pt x) f=0) → x∈H
    let conn:=fun H:Subgroup (M B n)ˣ=>∀ f g,zero H (f*g) → zero H f ∨ zero H g
    let solv:=fun H:Subgroup (M B n)ˣ=>H ≤ G ∧ closed H ∧ conn H ∧ Group.IsSolvable H
    ∀ Q N:Subgroup (M B n)ˣ,Q ≤ G → N ≤ G →
    let unip:=fun H:Subgroup (M B n)ˣ=>H ≤ Q ∧ closed H ∧ conn H ∧
      (∀ x∈Q,∀ y∈H,x*y*x⁻¹∈H) ∧ ∀ x∈H,(x.val-1)^n=0
    ((Q < G ∧ closed Q ∧
      (∀ f,zero Q f → f∈Ideal.span {q | zero Q q ∧ ∀ i,IsSeparable F (q.coeff i)}) ∧
      (∀ g,∀ x∈Q,∃ y∈Q,y.val=tw g x.val) ∧
      (∃ D₀:Subgroup (M B n)ˣ,D₀ ≤ Q ∧ solv D₀ ∧ ∀ H,solv H → D₀ ≤ H → H=D₀) ∧
      unip N ∧ (∀ H,unip H → H ≤ N)) ↔
    ∃ (b:X) (a:G), (∃ e∈D,pair e.1 b≠0) ∧ sep a.val.val ∧
      (∀ t:Fˣ,let z:=a.val.val * Matrix.diagonal (fun i=>(algebraMap F B t.val)^deg b i) * a.val.inv
              sep z ∧ ∀ g,tw g z=z) ∧
      ∀ x∈G,(x∈Q ↔ P (deg b) (a.val.inv*x.val*a.val)) ∧
        (x∈N ↔ U (deg b) (a.val.inv*x.val*a.val)))) := by
  intro p _ F _ _ _ B Γ M Z coord pt r J X pair D h α β h2 huniq hrefl hno2 hreg
    hpair_αβ _ _ _ hα_ker ev T pin model pos simple n w G σ _ hmod ⟨S, hS⟩
    hdeg_σ hσ_α hact_perm _ deg P U act d tw sep hloc hsep_tw hcoc_tw
    zero closed conn solv Q N hQG hNG unip
  -- Basic field characteristics & infinitude
  letI : CharP (RatFunc (ZMod p)) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (RatFunc (ZMod p))).injective p
  letI : CharP F p :=
    charP_of_injective_algebraMap (algebraMap (RatFunc (ZMod p)) F).injective p
  letI : CharP B p :=
    charP_of_injective_algebraMap (algebraMap F B).injective p
  letI : Infinite (RatFunc (ZMod p)) :=
    Infinite.of_injective (algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)))
      (IsFractionRing.injective _ _)
  letI : Infinite F :=
    Infinite.of_injective (algebraMap (RatFunc (ZMod p)) F)
      (algebraMap (RatFunc (ZMod p)) F).injective
  have hm : RPar.Roots.Shape G w D := hmod
  obtain ⟨Tc, ht⟩ := IRPC.shape_torus hm
  have hGcl : ResearchSupport.Defs.Ramanujan.PinOnlyC3.ZClosed G := IRPC.ZClosed_of_WG G hm.closed
  -- Galois action preserves G (combining S over ℤ with hact_perm)
  have hact_eq (g : Γ) (x : M B n) : act g x = RPar.ga σ g x := by
    ext i j; exact (RPar.ga_apply g x i j).symm
  have hact_G : ∀ g : Γ, ∀ x ∈ G, ∃ y ∈ G, y.val = RPar.ga σ g x.val := by
    intro g x hx
    have hmul_g (A C : M B n) :
        (Matrix.of fun i j => g ((A * C) i j)) =
        (Matrix.of fun i j => g (A i j)) * (Matrix.of fun i j => g (C i j)) := by
      ext i j; simp only [Matrix.of_apply]; rw [Matrix.mul_apply]
      exact (map_sum g _ _).trans (Finset.sum_congr rfl fun k _ => map_mul g _ _)
    have hone_g : (Matrix.of fun i j => g ((1 : M B n) i j)) = 1 := by
      ext i j
      change g ((1 : Matrix (Fin n) (Fin n) B) i j) = (1 : Matrix (Fin n) (Fin n) B) i j
      by_cases h' : i = j <;> simp [Matrix.one_apply, h']
    let xg : (M B n)ˣ :=
      ⟨Matrix.of fun i j => g (x.val i j), Matrix.of fun i j => g (x.inv i j),
        by rw [← hmul_g, x.val_inv, hone_g],
        by rw [← hmul_g, x.inv_val, hone_g]⟩
    have hxgG : xg ∈ G := (hS xg).mpr fun f hf => by
      have hcomp : ∀ q : MvPolynomial (Z n) ℤ,
          MvPolynomial.eval₂ (Int.castRingHom B) (pt xg) q =
          g (MvPolynomial.eval₂ (Int.castRingHom B) (pt x) q) := fun q => by
        induction q using MvPolynomial.induction_on with
        | C c => rw [MvPolynomial.eval₂_C, MvPolynomial.eval₂_C]; exact (map_intCast g c).symm
        | add u v hu hv => simp [map_add, hu, hv]
        | mul_X u z hu =>
          rcases z with ⟨_ | _, i, j⟩ <;> simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, map_mul, hu] <;> rfl
      rw [hcomp, (hS x).mp hx f hf, map_zero]
    obtain ⟨y, hyG, hyv⟩ := hact_perm g xg hxgG
    refine ⟨y, hyG, ?_⟩
    ext i j
    have := hyv (σ g⁻¹ i) (σ g⁻¹ j)
    simpa [RPar.ga_apply, xg] using this
  have hga_mul (g : Γ) (x y : M B n) : RPar.ga σ g (x * y) = RPar.ga σ g x * RPar.ga σ g y :=
    (RPar.ga σ g).map_mul x y
  have hga_one (g : Γ) : RPar.ga σ g (1 : M B n) = 1 :=
    (RPar.ga σ g).map_one
  have hent_eq (x : (M B n)ˣ) : ResearchSupport.Defs.Ramanujan.PinOnlyC3.entriesInv x = TcV.pt x.val x.inv :=
    funext fun ⟨b', i, j⟩ => by cases b' <;> rfl
  have hconn_iff (H : Subgroup (M B n)ˣ) :
      conn H ↔ ResearchSupport.Defs.Ramanujan.PinOnlyC3.ZIrreducible H := by
    constructor
    · intro hc f1 f2 ⟨h1, hh1, hf1⟩ ⟨h2, hh2, hf2⟩
      by_contra! hall
      have hmul0 : zero H (f1 * f2) := fun x hx => by
        rw [map_mul]
        by_cases h1x : MvPolynomial.eval (pt x) f1 = 0
        · rw [h1x, zero_mul]
        · have hne1 : MvPolynomial.eval (ResearchSupport.Defs.Ramanujan.PinOnlyC3.entriesInv x) f1 ≠ 0 := by
            rw [hent_eq]; exact h1x
          have h02 := hall x hx hne1
          rw [hent_eq] at h02
          change MvPolynomial.eval (pt x) f1 * MvPolynomial.eval (TcV.pt x.val x.inv) f2 = 0
          rw [h02, mul_zero]
      rcases hc f1 f2 hmul0 with hz1 | hz2
      · exact hf1 (by rw [hent_eq]; exact hz1 h1 hh1)
      · exact hf2 (by rw [hent_eq]; exact hz2 h2 hh2)
    · intro hi f1 f2 hmul
      by_cases hz1 : zero H f1
      · exact Or.inl hz1
      · by_cases hz2 : zero H f2
        · exact Or.inr hz2
        · exfalso
          have h1 : ∃ h ∈ H, MvPolynomial.eval (pt h) f1 ≠ 0 := by
            by_contra! h; exact hz1 h
          have h2' : ∃ h ∈ H, MvPolynomial.eval (pt h) f2 ≠ 0 := by
            by_contra! h; exact hz2 h
          obtain ⟨h1, hh1, hf1⟩ := h1
          obtain ⟨h2', hh2, hf2⟩ := h2'
          obtain ⟨x, hx, hx1, hx2⟩ := hi f1 f2
            ⟨h1, hh1, by rwa [hent_eq]⟩ ⟨h2', hh2, by rwa [hent_eq]⟩
          exact mul_ne_zero (by rwa [hent_eq] at hx1) (by rwa [hent_eq] at hx2)
            (by rw [← map_mul]; exact hmul x hx)
  have hsep_iff (x : M B n) : sep x ↔ RPar.sep F x := by
    constructor <;> intro hx i j
    · exact mem_separableClosure_iff.mpr (hx i j)
    · exact mem_separableClosure_iff.mp (hx i j)
  constructor
  · -- Forward direction (→)
    rintro ⟨hQ_lt, hQ_cl, hQ_sep, hQ_tw, ⟨D₀, hD₀Q, hD₀_solv, hD₀_max⟩, hN_unip, hN_max⟩
    have hD₀_borel : ResearchSupport.Defs.Ramanujan.PinOnlyC3.IsBorelOf D₀ G :=
      ⟨hD₀_solv.1, hD₀_solv.2.1, (hconn_iff D₀).mp hD₀_solv.2.2.1, hD₀_solv.2.2.2,
        fun C hDC hCG hCcl hCir hCsolv =>
          hD₀_max C ⟨hCG, hCcl, (hconn_iff C).mpr hCir, hCsolv⟩ hDC⟩
    obtain ⟨g0, hg0G, hD₀_eq⟩ := IRPC.borel_conj_std hm hreg ht hD₀_borel
    let Q' : Subgroup (M B n)ˣ := Q.map (MulAut.conj g0⁻¹).toMonoidHom
    let N' : Subgroup (M B n)ˣ := N.map (MulAut.conj g0⁻¹).toMonoidHom
    have hQ'_le : Q' ≤ G := by
      rintro _ ⟨x, hx, rfl⟩
      exact G.mul_mem (G.mul_mem (G.inv_mem hg0G) (hQG hx)) hg0G
    have hQ'_cl : ResearchSupport.Defs.Ramanujan.PinOnlyC3.ZClosed Q' := fun x hx => by
      have hxG : x ∈ G := hGcl x fun f hf => hx f fun y hy => hf y (hQ'_le hy)
      have hgx : g0 * x * g0⁻¹ ∈ Q := hQ_cl (g0 * x * g0⁻¹) fun f hf => by
        have h0 := hx (MvPolynomial.bind₁ (IRPC.conjVars g0) f) fun y ⟨z, hz, hy⟩ => by
          rw [hent_eq, IRPC.eval_conjVars, show g0 * y * g0⁻¹ = z by rw [← hy]; dsimp; group]
          exact hf z hz
        rwa [hent_eq, IRPC.eval_conjVars] at h0
      exact ⟨g0 * x * g0⁻¹, hgx, by dsimp; group⟩
    have hB0_le_Q' : IRPC.parabSub G (RPar.Roots.degree w h) ≤ Q' := fun x hx => by
      have hxD0 : g0 * x * g0⁻¹ ∈ D₀ := by
        rw [hD₀_eq]; exact ⟨x, hx, rfl⟩
      exact ⟨g0 * x * g0⁻¹, hD₀Q hxD0, by dsimp; group⟩
    obtain ⟨b0, _, hQ'_eq⟩ :=
      IRPC.std_parabolic_classify hm hreg hrefl h2 huniq hno2 ht hQ'_le hQ'_cl hB0_le_Q'
    have hQ0 : ∀ x ∈ G, x ∈ Q ↔ g0⁻¹ * x * g0 ∈ IRPC.parabSub G (RPar.Roots.degree w b0) := fun x _ => by
      rw [← hQ'_eq]
      constructor
      · intro hx; exact ⟨x, hx, rfl⟩
      · rintro ⟨y, hy, he⟩
        have : y = x := by have := congrArg (fun z => g0 * z * g0⁻¹) he; simpa [mul_assoc] using this
        exact this ▸ hy
    have hb0_ne : ∃ e ∈ D, TcV.pair e.1 b0 ≠ 0 := by
      by_contra! hall
      have hlev : G ≤ IRPC.leviSub G (RPar.Roots.degree w b0) := by
        apply FL.group_of_posStreams Tc (IRPC.ZIrred_of_irred_WG G hm.irr) hGcl
          (fun _ (hx : _ ∈ IRPC.leviSub G (RPar.Roots.degree w b0)) => hx.1)
          (IRPC.leviSub_irred hm b0) (IRPC.leviSub_closed hGcl _)
          (by rintro _ ⟨t, rfl⟩; exact ⟨Tc.inside ⟨t, rfl⟩, fun a c hac => by
            rw [ht t, TcV.T, Matrix.diagonal_apply_ne _ fun eq => hac (congrArg _ eq)]⟩)
        intro a ha ho
        obtain ⟨Y, hYG, hYn, hYw⟩ := ho
        have hYwt := (PinMatrix.weight_iff Tc.t ht a Y).mpr hYw
        obtain ⟨i0, j0, hij0⟩ : ∃ i0 j0 : Fin n, Y i0 j0 ≠ 0 := by
          by_contra! hh; exact hYn (Matrix.ext hh)
        have hne0 : i0 ≠ j0 := fun he => by subst he; exact ha (by rw [← hYwt i0 i0 hij0, sub_self])
        obtain ⟨c', hc'⟩ := RPar.Roots.witness hm (RPar.Roots.pinLie ((PinLines.pin_iff ht).mpr ⟨hYn, hYG, hYw⟩)) hne0 hij0
        rw [hYwt i0 j0 hij0] at hc'
        intro u hu
        refine ⟨hu.1, fun p' q hpq => ?_⟩
        by_contra hne'
        have hne'' : (u.val - 1) p' q ≠ 0 := by
          rw [Matrix.sub_apply, Matrix.one_apply_ne fun eq => hpq (congrArg _ eq), sub_zero]; exact hne'
        have hst := (IRPC.supported_posRay_sign ht b0 hu.2.1 hne'').1
        rw [hall (a, c') hc'] at hst; omega
      have hP0_eq : IRPC.parabSub G (RPar.Roots.degree w b0) = G :=
        le_antisymm (fun _ hx => hx.1) fun u hu =>
          ⟨hu, fun p' q hpq => (hlev hu).2 p' q hpq.ne⟩
      have hP0_lt : IRPC.parabSub G (RPar.Roots.degree w b0) ≠ G :=
        (hQ'_eq ▸ lt_of_le_of_ne hQ'_le fun heq =>
          hQ_lt.ne (le_antisymm hQG fun y hy => by
            obtain ⟨z, hz, he⟩ := heq.symm ▸ G.mul_mem (G.mul_mem (G.inv_mem hg0G) hy) hg0G
            have : z = y := by have := congrArg (fun u => g0 * u * g0⁻¹) he; simpa [mul_assoc] using this
            exact this ▸ hz)).ne
      exact hP0_lt hP0_eq
    obtain ⟨hN0_u, hN0_m⟩ := IRPC.radical_spec hm hreg hrefl h2 huniq hno2 ht b0
    have hN'_eq : N' = IRPC.radSub G (RPar.Roots.degree w b0) := by
      have hN'_u : N' ≤ IRPC.parabSub G (RPar.Roots.degree w b0) ∧ ResearchSupport.Defs.Ramanujan.PinOnlyC3.ZClosed N' ∧ ResearchSupport.Defs.Ramanujan.PinOnlyC3.ZIrreducible N' ∧
          ResearchSupport.Defs.Ramanujan.PinOnlyC3.NormalIn N' (IRPC.parabSub G (RPar.Roots.degree w b0)) ∧ ∀ x ∈ N', (x.val - 1) ^ n = 0 := by
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · rintro _ ⟨x, hx, rfl⟩; rw [← hQ'_eq]; exact ⟨x, hN_unip.1 hx, rfl⟩
        · intro x hx
          have hxG : x ∈ G := hGcl x fun f hf => hx f fun y ⟨z, hz, hy⟩ => by
            rw [← hy]; exact hf _ (G.mul_mem (G.mul_mem (G.inv_mem hg0G) (hNG hz)) hg0G)
          have hgx : g0 * x * g0⁻¹ ∈ N := hN_unip.2.1 (g0 * x * g0⁻¹) fun f hf => by
            have h0 := hx (MvPolynomial.bind₁ (IRPC.conjVars g0) f) fun y ⟨z, hz, hy⟩ => by
              rw [hent_eq, IRPC.eval_conjVars, show g0 * y * g0⁻¹ = z by rw [← hy]; dsimp; group]
              exact hf z hz
            rwa [hent_eq, IRPC.eval_conjVars] at h0
          exact ⟨g0 * x * g0⁻¹, hgx, by dsimp; group⟩
        · apply (hconn_iff N').mp
          intro f1 f2 hmul
          have h0 : zero N
              (MvPolynomial.bind₁ (IRPC.conjVars g0⁻¹) f1 * MvPolynomial.bind₁ (IRPC.conjVars g0⁻¹) f2) :=
            fun z hz => by
              rw [← map_mul, show pt z = TcV.pt z.val z.inv from rfl, IRPC.eval_conjVars]
              exact hmul _ ⟨z, hz, rfl⟩
          rcases hN_unip.2.2.1 _ _ h0 with h1 | h2'
          · left; rintro _ ⟨z, hz, rfl⟩
            have hz1 := h1 z hz; rwa [show pt z = TcV.pt z.val z.inv from rfl, IRPC.eval_conjVars] at hz1
          · right; rintro _ ⟨z, hz, rfl⟩
            have hz2 := h2' z hz; rwa [show pt z = TcV.pt z.val z.inv from rfl, IRPC.eval_conjVars] at hz2
        · refine ⟨fun _ ⟨x, hx, he⟩ => by rw [← hQ'_eq]; exact ⟨x, hN_unip.1 hx, he⟩,
            fun x hx y ⟨z, hz, hy⟩ => ?_⟩
          rw [← hQ'_eq] at hx
          obtain ⟨xq, hxqQ, hxq⟩ := hx
          refine ⟨xq * z * xq⁻¹, hN_unip.2.2.2.1 xq hxqQ z hz, ?_⟩
          rw [← hxq, ← hy]; dsimp; group
        · rintro _ ⟨x, hx, rfl⟩
          have hpow : ∀ k : ℕ, ((g0⁻¹ * x * g0).val - 1) ^ k = g0.inv * (x.val - 1) ^ k * g0.val := fun k => by
            induction k with
            | zero => simp [g0.inv_val]
            | succ k ih =>
              rw [pow_succ, pow_succ, ih]
              have h1 : (g0⁻¹ * x * g0).val - 1 = g0.inv * (x.val - 1) * g0.val := by
                change g0.inv * x.val * g0.val - 1 = _; rw [mul_sub, sub_mul, Matrix.mul_one, g0.inv_val]
              rw [h1]; simp only [Matrix.mul_assoc]
              rw [← Matrix.mul_assoc g0.val g0.inv, g0.val_inv, Matrix.one_mul]
          rw [show (MulAut.conj g0⁻¹).toMonoidHom x = g0⁻¹ * x * g0 by dsimp; group, hpow, hN_unip.2.2.2.2 x hx]; simp
      have hle1 : N' ≤ IRPC.radSub G (RPar.Roots.degree w b0) := hN0_m N' hN'_u
      have hN0_map_u : unip ((IRPC.radSub G (RPar.Roots.degree w b0)).map (MulAut.conj g0).toMonoidHom) := by
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · rintro _ ⟨x, hx, rfl⟩
          have hxQ' : x ∈ Q' := hQ'_eq.symm ▸ IRPC.radSub_le_parabSub _ hx
          obtain ⟨y, hyQ, hy⟩ := hxQ'
          have : (MulAut.conj g0).toMonoidHom x = y := by rw [← hy]; dsimp; group
          exact this ▸ hyQ
        · intro x hx
          have hxG : x ∈ G := hGcl x fun f hf => hx f fun y hy => by
            obtain ⟨z, hz, hy⟩ := hy
            rw [← hy]; exact hf _ (G.mul_mem (G.mul_mem hg0G (IRPC.radSub_le_parabSub _ hz).1) (G.inv_mem hg0G))
          have hgx : g0⁻¹ * x * g0 ∈ IRPC.radSub G (RPar.Roots.degree w b0) :=
            hN0_u.2.1 (g0⁻¹ * x * g0) fun f hf => by
              have h0 := hx (MvPolynomial.bind₁ (IRPC.conjVars g0⁻¹) f) fun y hy => by
                obtain ⟨z, hz, hy⟩ := hy
                rw [show pt y = TcV.pt y.val y.inv from rfl, IRPC.eval_conjVars,
                  show g0⁻¹ * y * (g0⁻¹)⁻¹ = z by rw [← hy]; dsimp; group]
                rw [← hent_eq z]; exact hf z hz
              rwa [show pt x = TcV.pt x.val x.inv from rfl, IRPC.eval_conjVars, ← hent_eq] at h0
          exact ⟨g0⁻¹ * x * g0, hgx, by dsimp; group⟩
        · apply (hconn_iff _).mpr
          intro f1 f2 hf1 hf2
          obtain ⟨z1, hz1, hz1e⟩ := hf1
          obtain ⟨z2, hz2, hz2e⟩ := hf2
          obtain ⟨y1, hy1, rfl⟩ := hz1
          obtain ⟨y2, hy2, rfl⟩ := hz2
          obtain ⟨y, hy, hy1n, hy2n⟩ := hN0_u.2.2.1
            (MvPolynomial.bind₁ (IRPC.conjVars g0) f1)
            (MvPolynomial.bind₁ (IRPC.conjVars g0) f2)
            ⟨y1, hy1, by rwa [hent_eq, IRPC.eval_conjVars, ← hent_eq]⟩
            ⟨y2, hy2, by rwa [hent_eq, IRPC.eval_conjVars, ← hent_eq]⟩
          exact ⟨g0 * y * g0⁻¹, ⟨y, hy, rfl⟩,
            by rwa [hent_eq, IRPC.eval_conjVars, ← hent_eq] at hy1n,
            by rwa [hent_eq, IRPC.eval_conjVars, ← hent_eq] at hy2n⟩
        · intro x hxQ y hy
          obtain ⟨z, hz, rfl⟩ := hy
          have hxq : g0⁻¹ * x * g0 ∈ IRPC.parabSub G (RPar.Roots.degree w b0) := by
            rw [← hQ'_eq]; exact ⟨x, hxQ, by dsimp; group⟩
          refine ⟨(g0⁻¹ * x * g0) * z * (g0⁻¹ * x * g0)⁻¹, hN0_u.2.2.2.1.2 _ hxq z hz, ?_⟩
          dsimp; group
        · rintro _ ⟨x, hx, rfl⟩
          have hpow : ∀ k : ℕ, ((g0 * x * g0⁻¹).val - 1) ^ k = g0.val * (x.val - 1) ^ k * g0.inv := fun k => by
            induction k with
            | zero => simp [g0.val_inv]
            | succ k ih =>
              rw [pow_succ, pow_succ, ih]
              have h1 : (g0 * x * g0⁻¹).val - 1 = g0.val * (x.val - 1) * g0.inv := by
                change g0.val * x.val * g0.inv - 1 = _; rw [mul_sub, sub_mul, Matrix.mul_one, g0.val_inv]
              rw [h1]; simp only [Matrix.mul_assoc]
              rw [← Matrix.mul_assoc g0.inv g0.val, g0.inv_val, Matrix.one_mul]
          rw [show (MulAut.conj g0).toMonoidHom x = g0 * x * g0⁻¹ from rfl, hpow, hN0_u.2.2.2.2 x hx]; simp
      have hle2 := hN_max _ hN0_map_u
      exact le_antisymm hle1 fun x hx => ⟨g0 * x * g0⁻¹, hle2 ⟨x, hx, rfl⟩, by dsimp; group⟩
    have hN0 : ∀ x ∈ G, x ∈ N ↔ g0⁻¹ * x * g0 ∈ IRPC.radSub G (RPar.Roots.degree w b0) := fun x _ => by
      rw [← hN'_eq]
      constructor
      · intro hx; exact ⟨x, hx, by dsimp; group⟩
      · rintro ⟨y, hy, he⟩
        have : y = x := by have := congrArg (fun z => g0 * z * g0⁻¹) he; simpa [mul_assoc] using this
        exact this ▸ hy
    obtain ⟨a0, ha0G, ha0_sep, hQ_a0, hN_a0⟩ :=
      IRPC.find_sep_chart p hS hm b0 hQG hQ_sep hg0G hQ0 hN0
    have hcoc_tw' : ∀ g k, ∀ x ∈ G,
        (d (g * k)).val.val * RPar.ga σ (g * k) x.val * (d (g * k)).val.inv =
        (d g).val.val * RPar.ga σ g ((d k).val.val * RPar.ga σ k x.val * (d k).val.inv) *
          (d g).val.inv := fun g k x hx => by
      have h := hcoc_tw g k x hx; dsimp only [tw] at h
      rwa [hact_eq, hact_eq, hact_eq] at h
    have hsep_tw' : ∀ g, ∀ x ∈ G, RPar.sep F x.val →
        RPar.sep F ((d g).val.val * RPar.ga σ g x.val * (d g).val.inv) := fun g x hx hs => by
      have h := (hsep_iff _).mpr (hsep_tw g x hx ((hsep_iff _).mp hs)); dsimp only [tw] at h
      rwa [hact_eq] at h
    have hP0_stab : ∀ g, ∀ x ∈ IRPC.parabSub G (RPar.Roots.degree w b0),
        ∃ y ∈ IRPC.parabSub G (RPar.Roots.degree w b0),
          y.val = a0.inv * ((d g).val.val * RPar.ga σ g (a0.val * x.val * a0.inv) *
            (d g).val.inv) * a0.val := by
      intro g x hx
      have haxQ : a0 * x * a0⁻¹ ∈ Q :=
        (hQ_a0 _ (G.mul_mem (G.mul_mem ha0G hx.1) (G.inv_mem ha0G))).mpr
          (by simpa [mul_assoc] using hx)
      obtain ⟨yQ, hyQ, hyv⟩ := hQ_tw g _ haxQ
      refine ⟨a0⁻¹ * yQ * a0, (hQ_a0 yQ (hQG hyQ)).mp hyQ, ?_⟩
      rw [show (a0⁻¹ * yQ * a0).val = a0.inv * yQ.val * a0.val from rfl, hyv]
      dsimp only [tw]; rw [hact_eq]; rfl
    obtain ⟨b, hb_ne, href1, href2, hfix_b⟩ :=
      IRPC.average_cocharacter p hm hreg hrefl h2 huniq hno2 ht hdeg_σ hσ_α hpair_αβ hα_ker
        hact_G d hloc hcoc_tw' ha0G hb0_ne hP0_stab
    have hPeq := IRPC.parabSub_eq_of_refines hm hrefl h2 href1 href2
    have hNeq := IRPC.radSub_eq_of_parab_eq hm hreg hrefl h2 huniq hno2 ht hPeq
    obtain ⟨a, haG, ha_sep, hconj_P, v, hvN, ha_eq, hrat⟩ :=
      IRPC.kill_unip_cocycle p hm hreg hrefl h2 huniq hno2 ht (β := β) hσ_α hα_ker hact_G d hloc
        hsep_tw' hcoc_tw' ha0G ha0_sep b (hPeq ▸ hP0_stab) hfix_b
    subst ha_eq
    have hdiag_eq (t : Fˣ) :
        Matrix.diagonal (fun i => (algebraMap F B t.val) ^ deg b i) =
        LiuWeyl.WY.pt (RPar.Roots.degree w b) (Units.map (algebraMap F B).toMonoidHom t) := by
      ext i j; simp only [LiuWeyl.WY.pt, Matrix.diagonal_apply]
      split_ifs
      · rw [Units.val_zpow_eq_zpow_val]; rfl
      · rfl
    refine ⟨b, ⟨a0 * v, haG⟩, hb_ne, (hsep_iff _).mpr ha_sep,
      fun t => ⟨by dsimp only; rw [hdiag_eq t]; exact (hsep_iff _).mpr (hrat t).1,
        fun g => by dsimp only [tw]; rw [hdiag_eq t, hact_eq]; exact (hrat t).2 g⟩, fun x hxG => ?_⟩
    have hvP : v ∈ IRPC.parabSub G (RPar.Roots.degree w b) := IRPC.radSub_le_parabSub _ hvN
    constructor
    · rw [hQ_a0 x hxG, hPeq]
      change a0⁻¹ * x * a0 ∈ IRPC.parabSub G (RPar.Roots.degree w b) ↔
        P (RPar.Roots.degree w b) ((a0 * v)⁻¹ * x * (a0 * v)).val
      have heq : (a0 * v)⁻¹ * x * (a0 * v) = v⁻¹ * (a0⁻¹ * x * a0) * v := by group
      rw [heq]
      constructor
      · intro hx; exact ((IRPC.parabSub G (RPar.Roots.degree w b)).mul_mem
          ((IRPC.parabSub G (RPar.Roots.degree w b)).mul_mem ((IRPC.parabSub G _).inv_mem hvP) hx) hvP).2
      · intro hx
        have hmem : v⁻¹ * (a0⁻¹ * x * a0) * v ∈ IRPC.parabSub G (RPar.Roots.degree w b) :=
          ⟨G.mul_mem (G.mul_mem (G.inv_mem hvP.1) (G.mul_mem (G.mul_mem (G.inv_mem ha0G) hxG) ha0G)) hvP.1, hx⟩
        have := (IRPC.parabSub G _).mul_mem ((IRPC.parabSub G _).mul_mem hvP hmem) ((IRPC.parabSub G _).inv_mem hvP)
        simpa [mul_assoc] using this
    · rw [hN_a0 x hxG, hNeq]
      change a0⁻¹ * x * a0 ∈ IRPC.radSub G (RPar.Roots.degree w b) ↔
        U (RPar.Roots.degree w b) ((a0 * v)⁻¹ * x * (a0 * v)).val
      have heq : (a0 * v)⁻¹ * x * (a0 * v) = v⁻¹ * (a0⁻¹ * x * a0) * v := by group
      rw [heq]
      constructor
      · intro hx; exact ((IRPC.radSub G (RPar.Roots.degree w b)).mul_mem
          ((IRPC.radSub G _).mul_mem ((IRPC.radSub G _).inv_mem hvN) hx) hvN).2
      · intro hx
        have hmem : v⁻¹ * (a0⁻¹ * x * a0) * v ∈ IRPC.radSub G (RPar.Roots.degree w b) :=
          ⟨G.mul_mem (G.mul_mem (G.inv_mem hvP.1) (G.mul_mem (G.mul_mem (G.inv_mem ha0G) hxG) ha0G)) hvP.1, hx⟩
        have := (IRPC.radSub G _).mul_mem ((IRPC.radSub G _).mul_mem hvN hmem) ((IRPC.radSub G _).inv_mem hvN)
        simpa [mul_assoc] using this
  · -- Reverse direction (←)
    rintro ⟨b, ⟨a, haG⟩, hb_ne, ha_sep, hz_rat, hQN⟩
    let e := RPar.Roots.degree w b
    let P0 := IRPC.parabSub G e
    let N0 := IRPC.radSub G e
    have hconj_cancel (A : Matrix (Fin n) (Fin n) B) : a.inv * (a.val * A * a.inv) * a.val = A := by
      rw [show a.inv * (a.val * A * a.inv) * a.val = (a.inv * a.val) * A * (a.inv * a.val)
        by simp only [mul_assoc], a.inv_val, Matrix.one_mul, Matrix.mul_one]
    have hQ_eq : Q = P0.map (MulAut.conj a).toMonoidHom := by
      ext x; constructor
      · intro hx
        have hP := (hQN x (hQG hx)).1.mp hx
        exact ⟨a⁻¹ * x * a, ⟨G.mul_mem (G.mul_mem (G.inv_mem haG) (hQG hx)) haG, hP⟩, by dsimp; group⟩
      · rintro ⟨y, hy, rfl⟩
        have hxG : a * y * a⁻¹ ∈ G := G.mul_mem (G.mul_mem haG hy.1) (G.inv_mem haG)
        exact (hQN _ hxG).1.mpr (by
          change P e (a.inv * (a.val * y.val * a.inv) * a.val)
          rw [hconj_cancel]; exact hy.2)
    have hN_eq : N = N0.map (MulAut.conj a).toMonoidHom := by
      ext x; constructor
      · intro hx
        have hU := (hQN x (hNG hx)).2.mp hx
        exact ⟨a⁻¹ * x * a, ⟨G.mul_mem (G.mul_mem (G.inv_mem haG) (hNG hx)) haG, hU⟩, by dsimp; group⟩
      · rintro ⟨y, hy, rfl⟩
        have hxG : a * y * a⁻¹ ∈ G := G.mul_mem (G.mul_mem haG hy.1) (G.inv_mem haG)
        exact (hQN _ hxG).2.mpr (by
          change U e (a.inv * (a.val * y.val * a.inv) * a.val)
          rw [hconj_cancel]; exact hy.2)
    have hQ_lt : Q < G := lt_of_le_of_ne hQG fun heq => (IRPC.parabolic_proper hm hrefl h2 hb_ne).ne
      (le_antisymm (fun _ hx => hx.1) fun y hy =>
        (hQN (a * y * a⁻¹) (G.mul_mem (G.mul_mem haG hy) (G.inv_mem haG))).1.mp
          (heq.symm ▸ G.mul_mem (G.mul_mem haG hy) (G.inv_mem haG)) |> fun hP =>
          ⟨hy, by
            change P e (a.inv * (a.val * y.val * a.inv) * a.val) at hP
            rwa [hconj_cancel] at hP⟩)
    have hQ_cl : closed Q := fun x hx => by
      have hxG : x ∈ G := hGcl x fun f hf => hx f fun y hy => hf y (hQG hy)
      have hax : a⁻¹ * x * a ∈ P0 := IRPC.parabSub_closed hGcl e (a⁻¹ * x * a) fun f hf => by
        have h0 := hx (MvPolynomial.bind₁ (IRPC.conjVars a⁻¹) f) fun y hy => by
          rw [show pt y = TcV.pt y.val y.inv from rfl, IRPC.eval_conjVars]
          rw [hQ_eq] at hy
          obtain ⟨z, hz, he⟩ := hy
          have : a⁻¹ * y * a = z := by rw [← he]; dsimp; group
          rw [← hent_eq]; exact hf _ (this ▸ hz)
        rwa [show pt x = TcV.pt x.val x.inv from rfl, IRPC.eval_conjVars, ← hent_eq] at h0
      rw [hQ_eq]; exact ⟨a⁻¹ * x * a, hax, by dsimp; group⟩
    have hQ_sep : ∀ f, zero Q f → f ∈ Ideal.span {q | zero Q q ∧ ∀ i, IsSeparable F (q.coeff i)} := by
      rw [hQ_eq]
      exact IRPC.sep_ideal_conj ((hsep_iff _).mp ha_sep)
        (IRPC.sep_ideal_of_int_cut p hS fun _ => Iff.rfl)
    have hQ_tw : ∀ g, ∀ x ∈ Q, ∃ y ∈ Q, y.val = tw g x.val := by
      intro g x hx
      obtain ⟨yg, hygG, hygv⟩ := hact_G g x (hQG hx)
      let y : (M B n)ˣ := (d g).val * yg * (d g).val⁻¹
      have hyG : y ∈ G := G.mul_mem (G.mul_mem (d g).property hygG) (G.inv_mem (d g).property)
      have hyv : y.val = tw g x.val := by
        change (d g).val.val * yg.val * (d g).val.inv = _; rw [hygv]; dsimp only [tw]; rw [hact_eq]
      refine ⟨y, (hQN y hyG).1.mpr ?_, hyv⟩
      intro i j hij
      let m : ℕ := (e j - e i).toNat
      have hm_pos : 0 < m := by have h' : 0 < e j - e i := sub_pos.mpr hij; dsimp [m]; omega
      let x0 : Matrix (Fin n) (Fin n) B := a.inv * x.val * a.val
      have hx0 : ∀ p' q, e p' < e q → x0 p' q = 0 := (hQN x (hQG hx)).1.mp hx
      let y0 : Matrix (Fin n) (Fin n) B := a.inv * y.val * a.val
      let Mpoly : Matrix (Fin n) (Fin n) (Polynomial B) := Matrix.of fun p' q =>
        Polynomial.C (g (x0 (σ g⁻¹ p') (σ g⁻¹ q))) *
          Polynomial.X ^ (e (σ g⁻¹ p') - e (σ g⁻¹ q)).toNat
      let ug : Matrix (Fin n) (Fin n) B := a.inv * (d g).val.val * RPar.ga σ g a.val
      let vg : Matrix (Fin n) (Fin n) B := RPar.ga σ g a.inv * (d g).val.inv * a.val
      let Qpoly : Polynomial B :=
        ∑ p' : Fin n, ∑ q : Fin n, Polynomial.C (ug i p') * Mpoly p' q * Polynomial.C (vg q j)
      let Rpoly : Polynomial B := Polynomial.X ^ m * Qpoly - Polynomial.C (y0 i j)
      have hR_root : ∀ t : Fˣ, Rpoly.eval (algebraMap F B t.val) = 0 := fun t => by
        let tB : B := algebraMap F B t.val
        let tBu : Bˣ := Units.map (algebraMap F B).toMonoidHom t
        have htB_ne : tB ≠ 0 := Units.ne_zero tBu
        let Dt : Matrix (Fin n) (Fin n) B := Matrix.diagonal fun k => tB ^ e k
        let Dti : Matrix (Fin n) (Fin n) B := Matrix.diagonal fun k => tB ^ (-e k)
        have hDt_inv : Dt * Dti = 1 := by
          ext p' q; simp only [Dt, Dti, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
          by_cases h' : p' = q
          · simp [h', mul_inv_cancel₀ (zpow_ne_zero _ htB_ne)]
          · simp [h']
        let zt : Matrix (Fin n) (Fin n) B := a.val * Dt * a.inv
        let zti : Matrix (Fin n) (Fin n) B := a.val * Dti * a.inv
        have hzt_eq : zt = a.val * Matrix.diagonal (fun k => (algebraMap F B t.val) ^ deg b k) * a.inv := rfl
        have htw_zt : tw g zt = zt := (hz_rat t).2 g
        have htw_mul (A C : Matrix (Fin n) (Fin n) B) : tw g (A * C) = tw g A * tw g C := by
          dsimp only [tw]; rw [hact_eq, hact_eq, hact_eq, hga_mul]
          rw [show (d g).val.val * (RPar.ga σ g A * RPar.ga σ g C) * (d g).val.inv =
            (d g).val.val * RPar.ga σ g A * ((d g).val.inv * (d g).val.val) * RPar.ga σ g C * (d g).val.inv by
            rw [(d g).val.inv_val, mul_one]; simp only [mul_assoc]]
          simp only [mul_assoc]
        have htw_one : tw g 1 = 1 := by
          dsimp only [tw]; rw [hact_eq, hga_one, Matrix.mul_one, (d g).val.val_inv]
        have htw_zti : tw g zti = zti := by
          have hm1 : zt * zti = 1 := by
            dsimp only [zt, zti]
            rw [show a.val * Dt * a.inv * (a.val * Dti * a.inv) =
              a.val * (Dt * ((a.inv * a.val) * Dti)) * a.inv by simp only [mul_assoc],
              a.inv_val, Matrix.one_mul, hDt_inv, Matrix.mul_one, a.val_inv]
          have hm2 : zt * tw g zti = 1 := by rw [← htw_zt, ← htw_mul, hm1, htw_one]
          have hm3 : zti * zt = 1 := by
            have hDti_inv : Dti * Dt = 1 := by
              ext p' q; simp only [Dt, Dti, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
              by_cases h' : p' = q
              · simp [h', inv_mul_cancel₀ (zpow_ne_zero _ htB_ne)]
              · simp [h']
            dsimp only [zt, zti]
            rw [show a.val * Dti * a.inv * (a.val * Dt * a.inv) =
              a.val * (Dti * ((a.inv * a.val) * Dt)) * a.inv by simp only [mul_assoc],
              a.inv_val, Matrix.one_mul, hDti_inv, Matrix.mul_one, a.val_inv]
          calc tw g zti = zti * (zt * tw g zti) := by rw [← Matrix.mul_assoc, hm3, Matrix.one_mul]
            _ = zti := by rw [hm2, Matrix.mul_one]
        have hlhs : Qpoly.eval tB = (a.inv * tw g (zt * x.val * zti) * a.val) i j := by
          have hzx : zt * x.val * zti = a.val * (Dt * x0 * Dti) * a.inv := by
            dsimp only [zt, zti, x0]
            simp only [mul_assoc]
          have hM_ev : Matrix.of (fun p' q => (Mpoly p' q).eval tB) = RPar.ga σ g (Dt * x0 * Dti) := by
            ext p' q
            simp only [Mpoly, Matrix.of_apply, Polynomial.eval_mul, Polynomial.eval_C,
              Polynomial.eval_pow, Polynomial.eval_X, RPar.ga_apply, Dt, Dti,
              Matrix.diagonal_mul, Matrix.mul_diagonal]
            rw [map_mul, map_mul, map_zpow₀, map_zpow₀, g.commutes t.val]
            by_cases hlt' : e (σ g⁻¹ p') < e (σ g⁻¹ q)
            · rw [hx0 _ _ hlt']; simp
            · have hnn : 0 ≤ e (σ g⁻¹ p') - e (σ g⁻¹ q) := by omega
              rw [show tB ^ e (σ g⁻¹ p') * g (x0 (σ g⁻¹ p') (σ g⁻¹ q)) * tB ^ (-e (σ g⁻¹ q)) =
                g (x0 (σ g⁻¹ p') (σ g⁻¹ q)) * (tB ^ e (σ g⁻¹ p') * tB ^ (-e (σ g⁻¹ q))) by ring,
                ← zpow_add₀ htB_ne, ← sub_eq_add_neg]
              exact congrArg (g _ * ·) (by rw [← zpow_natCast, Int.toNat_of_nonneg hnn])
          have hconj_ev : a.inv * tw g (zt * x.val * zti) * a.val =
              ug * RPar.ga σ g (Dt * x0 * Dti) * vg := by
            rw [hzx]; dsimp only [tw, ug, vg]
            rw [hact_eq, hga_mul, hga_mul]; simp only [mul_assoc]
          rw [hconj_ev, ← hM_ev]
          have hev_s {ι : Type} (s : Finset ι) (f : ι → Polynomial B) :
              (∑ k ∈ s, f k).eval tB = ∑ k ∈ s, (f k).eval tB :=
            map_sum (Polynomial.evalRingHom tB) f s
          simp only [Qpoly, hev_s, Polynomial.eval_mul, Polynomial.eval_C,
            Matrix.mul_apply, Matrix.of_apply]
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
        have hrhs : (a.inv * tw g (zt * x.val * zti) * a.val) i j = tB ^ (e i - e j) * y0 i j := by
          rw [htw_mul, htw_mul, htw_zt, htw_zti, ← hyv]
          have h1 : a.inv * (zt * y.val * zti) * a.val = Dt * y0 * Dti := by
            dsimp only [zt, zti, y0]
            rw [show a.inv * (a.val * Dt * a.inv * y.val * (a.val * Dti * a.inv)) * a.val =
              (a.inv * a.val) * (Dt * (a.inv * y.val * a.val) * Dti) * (a.inv * a.val)
              by simp only [mul_assoc],
              a.inv_val, Matrix.one_mul, Matrix.mul_one]
          rw [h1]; simp only [Dt, Dti, Matrix.diagonal_mul, Matrix.mul_diagonal]
          rw [show tB ^ e i * y0 i j * tB ^ (-e j) = (tB ^ e i * tB ^ (-e j)) * y0 i j by ring,
            ← zpow_add₀ htB_ne, ← sub_eq_add_neg]
        dsimp only [Rpoly, tB]
        simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
          Polynomial.eval_X, Polynomial.eval_C]
        rw [hlhs, hrhs]
        have hcancel : tB ^ m * (tB ^ (e i - e j) * y0 i j) = y0 i j := by
          rw [← mul_assoc, ← zpow_natCast, Int.toNat_of_nonneg (by omega : 0 ≤ e j - e i),
            ← zpow_add₀ htB_ne, show (e j - e i) + (e i - e j) = 0 by ring, zpow_zero, one_mul]
        rw [hcancel, sub_self]
      have hinf_img : ((algebraMap F B) '' (Set.univ \ ({0} : Set F))).Infinite :=
        (Set.infinite_univ.sdiff (Set.finite_singleton (0 : F))).image
          (fun _ _ _ _ he => (algebraMap F B).injective he)
      have hR0 : Rpoly = 0 := Rpoly.eq_zero_of_infinite_isRoot
        (hinf_img.mono (by rintro _ ⟨u, hu, rfl⟩; exact hR_root (Units.mk0 u hu.2)))
      have hev0 := congrArg (Polynomial.eval 0) hR0
      simp only [Rpoly, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_zero,
        zero_pow hm_pos.ne', zero_mul, zero_sub, neg_eq_zero] at hev0
      exact hev0
    have hD0_ex : ∃ D₀ : Subgroup (M B n)ˣ, D₀ ≤ Q ∧ solv D₀ ∧ ∀ H, solv H → D₀ ≤ H → H = D₀ := by
      obtain ⟨D0', hD0'P, hD0'b⟩ := IRPC.parabolic_has_borel hm hrefl h2 hreg ht b
      let D₀ := D0'.map (MulAut.conj a).toMonoidHom
      have hD0_le_Q : D₀ ≤ Q := by
        rw [hQ_eq]; rintro _ ⟨x, hx, rfl⟩; exact ⟨x, hD0'P hx, rfl⟩
      have hD0_solv : solv D₀ := by
        refine ⟨?_, ?_, ?_, ?_⟩
        · rintro _ ⟨x, hx, rfl⟩; exact G.mul_mem (G.mul_mem haG (hD0'b.1 hx)) (G.inv_mem haG)
        · intro x hx
          have hax : a⁻¹ * x * a ∈ D0' := hD0'b.2.1 (a⁻¹ * x * a) fun f hf => by
            have h0 := hx (MvPolynomial.bind₁ (IRPC.conjVars a⁻¹) f) fun _ ⟨z, hz, he⟩ => by
              rw [show pt _ = TcV.pt _ _ from rfl, IRPC.eval_conjVars,
                show a⁻¹ * _ * (a⁻¹)⁻¹ = z by rw [← he]; dsimp; group, ← hent_eq]
              exact hf z hz
            rwa [show pt x = TcV.pt x.val x.inv from rfl, IRPC.eval_conjVars, ← hent_eq] at h0
          exact ⟨a⁻¹ * x * a, hax, by dsimp; group⟩
        · apply (hconn_iff D₀).mpr
          intro f1 f2 ⟨y1, hy1, hy1e⟩ ⟨y2, hy2, hy2e⟩
          obtain ⟨z1, hz1, rfl⟩ := hy1
          obtain ⟨z2, hz2, rfl⟩ := hy2
          obtain ⟨z, hz, hz1e, hz2e⟩ := hD0'b.2.2.1
            (MvPolynomial.bind₁ (IRPC.conjVars a) f1)
            (MvPolynomial.bind₁ (IRPC.conjVars a) f2)
            ⟨z1, hz1, by rwa [hent_eq, IRPC.eval_conjVars, ← hent_eq]⟩
            ⟨z2, hz2, by rwa [hent_eq, IRPC.eval_conjVars, ← hent_eq]⟩
          exact ⟨a * z * a⁻¹, ⟨z, hz, rfl⟩,
            by rwa [hent_eq, IRPC.eval_conjVars, ← hent_eq] at hz1e,
            by rwa [hent_eq, IRPC.eval_conjVars, ← hent_eq] at hz2e⟩
        · haveI := hD0'b.2.2.2.1
          exact Group.isSolvable_of_surjective
            (f := (MulAut.conj a).toMonoidHom.comp D0'.subtype |>.codRestrict D₀ fun x => ⟨x.val, x.property, rfl⟩)
            fun ⟨_, z, hz, rfl⟩ => ⟨⟨z, hz⟩, rfl⟩
      refine ⟨D₀, hD0_le_Q, hD0_solv, fun H hHs hD0H => ?_⟩
      let H' := H.map (MulAut.conj a⁻¹).toMonoidHom
      have hH'_s : solv H' := by
        refine ⟨?_, ?_, ?_, ?_⟩
        · rintro _ ⟨x, hx, rfl⟩; exact G.mul_mem (G.mul_mem (G.inv_mem haG) (hHs.1 hx)) haG
        · intro x hx
          have hax : a * x * a⁻¹ ∈ H := hHs.2.1 (a * x * a⁻¹) fun f hf => by
            have h0 := hx (MvPolynomial.bind₁ (IRPC.conjVars a) f) fun _ ⟨z, hz, he⟩ => by
              rw [show pt _ = TcV.pt _ _ from rfl, IRPC.eval_conjVars,
                show a * _ * a⁻¹ = z by rw [← he]; dsimp; group]
              exact hf z hz
            rwa [show pt x = TcV.pt x.val x.inv from rfl, IRPC.eval_conjVars] at h0
          exact ⟨a * x * a⁻¹, hax, by dsimp; group⟩
        · intro f1 f2 hmul
          have h0 : zero H
              (MvPolynomial.bind₁ (IRPC.conjVars a⁻¹) f1 * MvPolynomial.bind₁ (IRPC.conjVars a⁻¹) f2) :=
            fun z hz => by
              rw [← map_mul, show pt z = TcV.pt z.val z.inv from rfl, IRPC.eval_conjVars]
              exact hmul _ ⟨z, hz, rfl⟩
          rcases hHs.2.2.1 _ _ h0 with h1 | h2'
          · left; rintro _ ⟨z, hz, rfl⟩
            have hz1 := h1 z hz; rwa [show pt z = TcV.pt z.val z.inv from rfl, IRPC.eval_conjVars] at hz1
          · right; rintro _ ⟨z, hz, rfl⟩
            have hz2 := h2' z hz; rwa [show pt z = TcV.pt z.val z.inv from rfl, IRPC.eval_conjVars] at hz2
        · haveI := hHs.2.2.2
          exact Group.isSolvable_of_surjective
            (f := (MulAut.conj a⁻¹).toMonoidHom.comp H.subtype |>.codRestrict H' fun x => ⟨x.val, x.property, rfl⟩)
            fun ⟨_, z, hz, rfl⟩ => ⟨⟨z, hz⟩, rfl⟩
      have hD0'H' : D0' ≤ H' := fun x hx => ⟨a * x * a⁻¹, hD0H ⟨x, hx, rfl⟩, by dsimp; group⟩
      have heq' := hD0'b.2.2.2.2 H' hD0'H' hH'_s.1 hH'_s.2.1 ((hconn_iff H').mp hH'_s.2.2.1) hH'_s.2.2.2
      ext x; constructor
      · intro hx
        have hmem : a⁻¹ * x * a ∈ H' := ⟨x, hx, by dsimp; group⟩
        rw [heq'] at hmem
        exact ⟨a⁻¹ * x * a, hmem, by dsimp; group⟩
      · exact fun hx => hD0H hx
    obtain ⟨hN0_u, hN0_m⟩ := IRPC.radical_spec hm hreg hrefl h2 huniq hno2 ht b
    have hN_u : unip N := by
      rw [hN_eq]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rintro _ ⟨x, hx, rfl⟩; rw [hQ_eq]; exact ⟨x, hN0_u.1 hx, rfl⟩
      · intro x hx
        have hax : a⁻¹ * x * a ∈ N0 := hN0_u.2.1 (a⁻¹ * x * a) fun f hf => by
          have h0 := hx (MvPolynomial.bind₁ (IRPC.conjVars a⁻¹) f) fun y hy => by
            obtain ⟨z, hz, he⟩ := hy
            rw [show pt y = TcV.pt y.val y.inv from rfl, IRPC.eval_conjVars,
              show a⁻¹ * y * (a⁻¹)⁻¹ = z by rw [← he]; dsimp; group, ← hent_eq]
            exact hf z hz
          rwa [show pt x = TcV.pt x.val x.inv from rfl, IRPC.eval_conjVars, ← hent_eq] at h0
        exact ⟨a⁻¹ * x * a, hax, by dsimp; group⟩
      · apply (hconn_iff _).mpr
        intro f1 f2 ⟨y1, hy1, hy1e⟩ ⟨y2, hy2, hy2e⟩
        obtain ⟨z1, hz1, rfl⟩ := hy1
        obtain ⟨z2, hz2, rfl⟩ := hy2
        obtain ⟨z, hz, hz1e, hz2e⟩ := hN0_u.2.2.1
          (MvPolynomial.bind₁ (IRPC.conjVars a) f1)
          (MvPolynomial.bind₁ (IRPC.conjVars a) f2)
          ⟨z1, hz1, by rwa [hent_eq, IRPC.eval_conjVars, ← hent_eq]⟩
          ⟨z2, hz2, by rwa [hent_eq, IRPC.eval_conjVars, ← hent_eq]⟩
        exact ⟨a * z * a⁻¹, ⟨z, hz, rfl⟩,
          by rwa [hent_eq, IRPC.eval_conjVars, ← hent_eq] at hz1e,
          by rwa [hent_eq, IRPC.eval_conjVars, ← hent_eq] at hz2e⟩
      · intro x hxQ y hy
        obtain ⟨z, hz, rfl⟩ := hy
        rw [hQ_eq] at hxQ; obtain ⟨xq, hxq, rfl⟩ := hxQ
        exact ⟨xq * z * xq⁻¹, hN0_u.2.2.2.1.2 xq hxq z hz, by dsimp; group⟩
      · rintro _ ⟨x, hx, rfl⟩
        have hpow : ∀ k : ℕ, ((a * x * a⁻¹).val - 1) ^ k = a.val * (x.val - 1) ^ k * a.inv := fun k => by
          induction k with
          | zero => simp [a.val_inv]
          | succ k ih =>
            rw [pow_succ, pow_succ, ih]
            have h1 : (a * x * a⁻¹).val - 1 = a.val * (x.val - 1) * a.inv := by
              change a.val * x.val * a.inv - 1 = _; rw [mul_sub, sub_mul, Matrix.mul_one, a.val_inv]
            rw [h1]; simp only [mul_assoc]
            rw [← mul_assoc a.inv a.val, a.inv_val, Matrix.one_mul]
        rw [show (MulAut.conj a).toMonoidHom x = a * x * a⁻¹ from rfl, hpow, hN0_u.2.2.2.2 x hx,
          Matrix.mul_zero, Matrix.zero_mul]
    have hN_m : ∀ H, unip H → H ≤ N := fun H hHu => by
      let H' := H.map (MulAut.conj a⁻¹).toMonoidHom
      have hH'_u : H' ≤ P0 ∧ ResearchSupport.Defs.Ramanujan.PinOnlyC3.ZClosed H' ∧ ResearchSupport.Defs.Ramanujan.PinOnlyC3.ZIrreducible H' ∧
          ResearchSupport.Defs.Ramanujan.PinOnlyC3.NormalIn H' P0 ∧ ∀ x ∈ H', (x.val - 1) ^ n = 0 := by
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · rintro _ ⟨x, hx, rfl⟩
          have hxQ := hHu.1 hx; rw [hQ_eq] at hxQ
          obtain ⟨xq, hxq, he⟩ := hxQ
          have : (MulAut.conj a⁻¹).toMonoidHom x = xq := by rw [← he]; dsimp; group
          exact this ▸ hxq
        · intro x hx
          have hax : a * x * a⁻¹ ∈ H := hHu.2.1 (a * x * a⁻¹) fun f hf => by
            have h0 := hx (MvPolynomial.bind₁ (IRPC.conjVars a) f) fun y hy => by
              obtain ⟨z, hz, he⟩ := hy
              rw [hent_eq, IRPC.eval_conjVars, show a * y * a⁻¹ = z by rw [← he]; dsimp; group]
              exact hf z hz
            rwa [hent_eq, IRPC.eval_conjVars] at h0
          exact ⟨a * x * a⁻¹, hax, by dsimp; group⟩
        · apply (hconn_iff H').mp
          intro f1 f2 hmul
          have h0 : zero H
              (MvPolynomial.bind₁ (IRPC.conjVars a⁻¹) f1 * MvPolynomial.bind₁ (IRPC.conjVars a⁻¹) f2) :=
            fun z hz => by
              rw [← map_mul, show pt z = TcV.pt z.val z.inv from rfl, IRPC.eval_conjVars]
              exact hmul _ ⟨z, hz, rfl⟩
          rcases hHu.2.2.1 _ _ h0 with h1 | h2'
          · left; rintro _ ⟨z, hz, rfl⟩
            have hz1 := h1 z hz; rwa [show pt z = TcV.pt z.val z.inv from rfl, IRPC.eval_conjVars] at hz1
          · right; rintro _ ⟨z, hz, rfl⟩
            have hz2 := h2' z hz; rwa [show pt z = TcV.pt z.val z.inv from rfl, IRPC.eval_conjVars] at hz2
        · refine ⟨fun _ ⟨x, hx, he⟩ => by
            have hxQ := hHu.1 hx; rw [hQ_eq] at hxQ
            obtain ⟨xq, hxq, he2⟩ := hxQ
            rw [← he, show (MulAut.conj a⁻¹).toMonoidHom x = xq by rw [← he2]; dsimp; group]; exact hxq,
            fun x hx y hy => by
              obtain ⟨z, hz, rfl⟩ := hy
              exact ⟨(a * x * a⁻¹) * z * (a * x * a⁻¹)⁻¹,
                hHu.2.2.2.1 _ (by rw [hQ_eq]; exact ⟨x, hx, rfl⟩) z hz, by dsimp; group⟩⟩
        · rintro _ ⟨x, hx, rfl⟩
          have hpow : ∀ k : ℕ, ((a⁻¹ * x * a).val - 1) ^ k = a.inv * (x.val - 1) ^ k * a.val := fun k => by
            induction k with
            | zero => simp [a.inv_val]
            | succ k ih =>
              rw [pow_succ, pow_succ, ih]
              have h1 : (a⁻¹ * x * a).val - 1 = a.inv * (x.val - 1) * a.val := by
                change a.inv * x.val * a.val - 1 = _; rw [mul_sub, sub_mul, Matrix.mul_one, a.inv_val]
              rw [h1]; simp only [mul_assoc]
              rw [← mul_assoc a.val a.inv, a.val_inv, Matrix.one_mul]
          rw [show (MulAut.conj a⁻¹).toMonoidHom x = a⁻¹ * x * a by dsimp; group, hpow, hHu.2.2.2.2 x hx,
            Matrix.mul_zero, Matrix.zero_mul]
      have hle' := hN0_m H' hH'_u
      intro x hx; rw [hN_eq]; exact ⟨a⁻¹ * x * a, hle' ⟨x, hx, rfl⟩, by dsimp; group⟩
    exact ⟨hQ_lt, hQ_cl, hQ_sep, hQ_tw, hD0_ex, hN_u, hN_m⟩
