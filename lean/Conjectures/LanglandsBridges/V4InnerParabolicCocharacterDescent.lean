import Mathlib
import Conjectures.LanglandsBridges.V4RationalParabolicRadicalConjugacy
import Conjectures.LanglandsBridges.V4InnerParabolicCocharacterDescent.Alg
import Conjectures.LanglandsBridges.V4InnerParabolicCocharacterDescent.Parabolic
import Conjectures.LanglandsBridges.V4InnerParabolicCocharacterDescent.Classify
import Conjectures.LanglandsBridges.V4InnerParabolicCocharacterDescent.Descent

theorem Conjectures.LanglandsBridges.V4InnerParabolicCocharacterDescent : (by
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
    ∀ Q N:Subgroup (M B n)ˣ,Q ≤ G → N ≤ G →
    (∃ (b:X) (a:G), (∃ e∈D,pair e.1 b≠0) ∧ sep a.val.val ∧
      ∀ x∈G,(x∈Q ↔ P (deg b) (a.val.inv*x.val*a.val)) ∧
        (x∈N ↔ U (deg b) (a.val.inv*x.val*a.val))) →
    ((∀ g,∀ x∈Q,∃ y∈Q,y.val=tw g x.val) ↔
    ∃ (b:X) (a:G), (∃ e∈D,pair e.1 b≠0) ∧ sep a.val.val ∧
      (∀ t:Fˣ,let z:=a.val.val * Matrix.diagonal (fun i=>(algebraMap F B t.val)^deg b i) * a.val.inv
              sep z ∧ ∀ g,tw g z=z) ∧
      ∀ x∈G,(x∈Q ↔ P (deg b) (a.val.inv*x.val*a.val)) ∧
        (x∈N ↔ U (deg b) (a.val.inv*x.val*a.val)))) := by
  intro p _ F _ _ _ B Γ M Z coord pt r J X pair D h α β h2 huniq hrefl hno2 hreg
    hpair_αβ _ _ _ hα_ker ev T pin model pos simple n w G σ _ hmod ⟨S, hS⟩
    hdeg_σ hσ_α hact_perm _ deg P U act d tw sep hloc hsep_tw hcoc_tw
    Q N hQG hNG hsplit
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
  obtain ⟨Tc, ht⟩ := IPCD.shape_torus hm
  have hGcl : ResearchSupport.Defs.Ramanujan.C3.ZClosed G := IPCD.ZClosed_of_WG G hm.closed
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
  have hsep_iff (x : M B n) : sep x ↔ RPar.sep F x := by
    constructor <;> intro hx i j
    · exact mem_separableClosure_iff.mpr (hx i j)
    · exact mem_separableClosure_iff.mp (hx i j)
  constructor
  · -- Forward direction (→)
    intro hQ_tw
    obtain ⟨b0, ⟨a0, ha0G⟩, hb0_ne, ha0_sep_s, hQN0⟩ := hsplit
    have ha0_sep : RPar.sep F a0.val := (hsep_iff _).mp ha0_sep_s
    have hQ_a0 : ∀ x ∈ G, x ∈ Q ↔ a0⁻¹ * x * a0 ∈ IPCD.parabSub G (RPar.Roots.degree w b0) := by
      intro x hxG
      have haxG : a0⁻¹ * x * a0 ∈ G := G.mul_mem (G.mul_mem (G.inv_mem ha0G) hxG) ha0G
      exact (hQN0 x hxG).1.trans ⟨fun hp => ⟨haxG, hp⟩, fun hp => hp.2⟩
    have hN_a0 : ∀ x ∈ G, x ∈ N ↔ a0⁻¹ * x * a0 ∈ IPCD.radSub G (RPar.Roots.degree w b0) := by
      intro x hxG
      have haxG : a0⁻¹ * x * a0 ∈ G := G.mul_mem (G.mul_mem (G.inv_mem ha0G) hxG) ha0G
      exact (hQN0 x hxG).2.trans ⟨fun hu => ⟨haxG, hu⟩, fun hu => hu.2⟩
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
    have hP0_stab : ∀ g, ∀ x ∈ IPCD.parabSub G (RPar.Roots.degree w b0),
        ∃ y ∈ IPCD.parabSub G (RPar.Roots.degree w b0),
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
      IPCD.average_cocharacter p hm hreg hrefl h2 huniq hno2 ht hdeg_σ hσ_α hpair_αβ hα_ker
        hact_G d hloc hcoc_tw' ha0G hb0_ne hP0_stab
    have hPeq := IPCD.parabSub_eq_of_refines hm hrefl h2 href1 href2
    have hNeq := IPCD.radSub_eq_of_parab_eq hm hreg hrefl h2 huniq hno2 ht hPeq
    obtain ⟨a, haG, ha_sep, hconj_P, v, hvN, ha_eq, hrat⟩ :=
      IPCD.kill_unip_cocycle p hm hreg hrefl h2 huniq hno2 ht (β := β) hσ_α hα_ker hact_G d hloc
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
    have hvP : v ∈ IPCD.parabSub G (RPar.Roots.degree w b) := IPCD.radSub_le_parabSub _ hvN
    constructor
    · rw [hQ_a0 x hxG, hPeq]
      change a0⁻¹ * x * a0 ∈ IPCD.parabSub G (RPar.Roots.degree w b) ↔
        P (RPar.Roots.degree w b) ((a0 * v)⁻¹ * x * (a0 * v)).val
      have heq : (a0 * v)⁻¹ * x * (a0 * v) = v⁻¹ * (a0⁻¹ * x * a0) * v := by group
      rw [heq]
      constructor
      · intro hx; exact ((IPCD.parabSub G (RPar.Roots.degree w b)).mul_mem
          ((IPCD.parabSub G (RPar.Roots.degree w b)).mul_mem ((IPCD.parabSub G _).inv_mem hvP) hx) hvP).2
      · intro hx
        have hmem : v⁻¹ * (a0⁻¹ * x * a0) * v ∈ IPCD.parabSub G (RPar.Roots.degree w b) :=
          ⟨G.mul_mem (G.mul_mem (G.inv_mem hvP.1) (G.mul_mem (G.mul_mem (G.inv_mem ha0G) hxG) ha0G)) hvP.1, hx⟩
        have := (IPCD.parabSub G _).mul_mem ((IPCD.parabSub G _).mul_mem hvP hmem) ((IPCD.parabSub G _).inv_mem hvP)
        simpa [mul_assoc] using this
    · rw [hN_a0 x hxG, hNeq]
      change a0⁻¹ * x * a0 ∈ IPCD.radSub G (RPar.Roots.degree w b) ↔
        U (RPar.Roots.degree w b) ((a0 * v)⁻¹ * x * (a0 * v)).val
      have heq : (a0 * v)⁻¹ * x * (a0 * v) = v⁻¹ * (a0⁻¹ * x * a0) * v := by group
      rw [heq]
      constructor
      · intro hx; exact ((IPCD.radSub G (RPar.Roots.degree w b)).mul_mem
          ((IPCD.radSub G _).mul_mem ((IPCD.radSub G _).inv_mem hvN) hx) hvN).2
      · intro hx
        have hmem : v⁻¹ * (a0⁻¹ * x * a0) * v ∈ IPCD.radSub G (RPar.Roots.degree w b) :=
          ⟨G.mul_mem (G.mul_mem (G.inv_mem hvP.1) (G.mul_mem (G.mul_mem (G.inv_mem ha0G) hxG) ha0G)) hvP.1, hx⟩
        have := (IPCD.radSub G _).mul_mem ((IPCD.radSub G _).mul_mem hvN hmem) ((IPCD.radSub G _).inv_mem hvN)
        simpa [mul_assoc] using this
  · -- Reverse direction (←)
    rintro ⟨b, ⟨a, haG⟩, hb_ne, ha_sep, hz_rat, hQN⟩
    let e := RPar.Roots.degree w b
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
    exact hQ_tw
