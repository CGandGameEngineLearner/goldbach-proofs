import Mathlib
import Conjectures.LanglandsBridges.V4RationalParabolicRadicalConjugacy
import Conjectures.LanglandsBridges.V4SplitParabolicRadicalClassification.Alg
import Conjectures.LanglandsBridges.V4SplitParabolicRadicalClassification.Parabolic
import Conjectures.LanglandsBridges.V4SplitParabolicRadicalClassification.Classify
import Conjectures.LanglandsBridges.V4SplitParabolicRadicalClassification.StdClassify
import Conjectures.LanglandsBridges.V4SplitParabolicRadicalClassification.FindChart

theorem Conjectures.LanglandsBridges.V4SplitParabolicRadicalClassification : (by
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
    ∀ (D:Finset (X × X)) (h:X),
    (∀ d∈D,pair d.1 d.2=2) →
    (∀ d∈D,∀ e∈D,(d.1=e.1 ∨ d.2=e.2) → d=e) →
    (∀ d∈D,∀ e∈D,
      (e.1 - pair e.1 d.2 • d.1,e.2 - pair d.1 e.2 • d.2)∈D) →
    (∀ d∈D,∀ e∈D,e.1 ≠ (2:ℤ) • d.1 ∧ e.2 ≠ (2:ℤ) • d.2) →
    (∀ d∈D,pair d.1 h≠0) →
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
    ∀ (n:ℕ) (w:Fin n→X) (G:Subgroup (M B n)ˣ),
    0 < n → model G w D →
    (∃ S:Set (MvPolynomial (Z n) ℤ),∀ x,x∈G↔
      ∀ f∈S,MvPolynomial.eval₂ (Int.castRingHom B) (pt x) f=0) →
    let deg:=fun (b:X) i=>pair (w i) b
    let P:=fun (e:Fin n→ℤ) (x:M B n)=>∀ i j,e i < e j → x i j=0
    let U:=fun (e:Fin n→ℤ) (x:M B n)=>∀ i j,e i ≤ e j → x i j=(1:M B n) i j
    let sep:=fun x:M B n=>∀ i j,IsSeparable F (x i j)
    let zero:=fun (H:Subgroup (M B n)ˣ) (f:MvPolynomial (Z n) B)=>∀ x∈H,MvPolynomial.eval (pt x) f=0
    let closed:=fun H:Subgroup (M B n)ˣ=>∀ x:(M B n)ˣ,(∀ f,zero H f → MvPolynomial.eval (pt x) f=0) → x∈H
    let conn:=fun H:Subgroup (M B n)ˣ=>∀ f g,zero H (f*g) → zero H f ∨ zero H g
    let solv:=fun H:Subgroup (M B n)ˣ=>H ≤ G ∧ closed H ∧ conn H ∧ Group.IsSolvable H
    ∀ Q N:Subgroup (M B n)ˣ,Q ≤ G → N ≤ G →
    let unip:=fun H:Subgroup (M B n)ˣ=>H ≤ Q ∧ closed H ∧ conn H ∧
      (∀ x∈Q,∀ y∈H,x*y*x⁻¹∈H) ∧ ∀ x∈H,(x.val-1)^n=0
    ((Q < G ∧ closed Q ∧
      (∀ f,zero Q f → f∈Ideal.span {q | zero Q q ∧ ∀ i,IsSeparable F (q.coeff i)}) ∧
      (∃ D₀:Subgroup (M B n)ˣ,D₀ ≤ Q ∧ solv D₀ ∧ ∀ H,solv H → D₀ ≤ H → H=D₀) ∧
      unip N ∧ (∀ H,unip H → H ≤ N)) ↔
    ∃ (b:X) (a:G), (∃ e∈D,pair e.1 b≠0) ∧ sep a.val.val ∧
      ∀ x∈G,(x∈Q ↔ P (deg b) (a.val.inv*x.val*a.val)) ∧
        (x∈N ↔ U (deg b) (a.val.inv*x.val*a.val)))) := by
  intro p _ F _ _ _ B Γ M Z coord pt r J X pair D h h2 huniq hrefl hno2 hreg
    ev T pin model n w G _ hmod ⟨S, hS⟩ deg P U sep zero closed conn solv Q N hQG hNG unip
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
  obtain ⟨Tc, ht⟩ := SPRC.shape_torus hm
  have hGcl : ResearchSupport.Defs.Ramanujan.C3.ZClosed G := SPRC.ZClosed_of_WG G hm.closed
  have hent_eq (x : (M B n)ˣ) : ResearchSupport.Defs.Ramanujan.C3.entriesInv x = TcV.pt x.val x.inv :=
    funext fun ⟨b', i, j⟩ => by cases b' <;> rfl
  have hconn_iff (H : Subgroup (M B n)ˣ) :
      conn H ↔ ResearchSupport.Defs.Ramanujan.C3.ZIrreducible H := by
    constructor
    · intro hc f1 f2 ⟨h1, hh1, hf1⟩ ⟨h2, hh2, hf2⟩
      by_contra! hall
      have hmul0 : zero H (f1 * f2) := fun x hx => by
        rw [map_mul]
        by_cases h1x : MvPolynomial.eval (pt x) f1 = 0
        · rw [h1x, zero_mul]
        · have hne1 : MvPolynomial.eval (ResearchSupport.Defs.Ramanujan.C3.entriesInv x) f1 ≠ 0 := by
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
    rintro ⟨hQ_lt, hQ_cl, hQ_sep, ⟨D₀, hD₀Q, hD₀_solv, hD₀_max⟩, hN_unip, hN_max⟩
    have hD₀_borel : ResearchSupport.Defs.Ramanujan.C3.IsBorelOf D₀ G :=
      ⟨hD₀_solv.1, hD₀_solv.2.1, (hconn_iff D₀).mp hD₀_solv.2.2.1, hD₀_solv.2.2.2,
        fun C hDC hCG hCcl hCir hCsolv =>
          hD₀_max C ⟨hCG, hCcl, (hconn_iff C).mpr hCir, hCsolv⟩ hDC⟩
    obtain ⟨g0, hg0G, hD₀_eq⟩ := SPRC.borel_conj_std hm hreg ht hD₀_borel
    let Q' : Subgroup (M B n)ˣ := Q.map (MulAut.conj g0⁻¹).toMonoidHom
    let N' : Subgroup (M B n)ˣ := N.map (MulAut.conj g0⁻¹).toMonoidHom
    have hQ'_le : Q' ≤ G := by
      rintro _ ⟨x, hx, rfl⟩
      exact G.mul_mem (G.mul_mem (G.inv_mem hg0G) (hQG hx)) hg0G
    have hQ'_cl : ResearchSupport.Defs.Ramanujan.C3.ZClosed Q' := fun x hx => by
      have hxG : x ∈ G := hGcl x fun f hf => hx f fun y hy => hf y (hQ'_le hy)
      have hgx : g0 * x * g0⁻¹ ∈ Q := hQ_cl (g0 * x * g0⁻¹) fun f hf => by
        have h0 := hx (MvPolynomial.bind₁ (SPRC.conjVars g0) f) fun y ⟨z, hz, hy⟩ => by
          rw [hent_eq, SPRC.eval_conjVars, show g0 * y * g0⁻¹ = z by rw [← hy]; dsimp; group]
          exact hf z hz
        rwa [hent_eq, SPRC.eval_conjVars] at h0
      exact ⟨g0 * x * g0⁻¹, hgx, by dsimp; group⟩
    have hB0_le_Q' : SPRC.parabSub G (RPar.Roots.degree w h) ≤ Q' := fun x hx => by
      have hxD0 : g0 * x * g0⁻¹ ∈ D₀ := by
        rw [hD₀_eq]; exact ⟨x, hx, rfl⟩
      exact ⟨g0 * x * g0⁻¹, hD₀Q hxD0, by dsimp; group⟩
    obtain ⟨b0, _, hQ'_eq⟩ :=
      SPRC.std_parabolic_classify hm hreg hrefl h2 huniq hno2 ht hQ'_le hQ'_cl hB0_le_Q'
    have hQ0 : ∀ x ∈ G, x ∈ Q ↔ g0⁻¹ * x * g0 ∈ SPRC.parabSub G (RPar.Roots.degree w b0) := fun x _ => by
      rw [← hQ'_eq]
      constructor
      · intro hx; exact ⟨x, hx, rfl⟩
      · rintro ⟨y, hy, he⟩
        have : y = x := by have := congrArg (fun z => g0 * z * g0⁻¹) he; simpa [mul_assoc] using this
        exact this ▸ hy
    have hb0_ne : ∃ e ∈ D, TcV.pair e.1 b0 ≠ 0 := by
      by_contra! hall
      have hlev : G ≤ SPRC.leviSub G (RPar.Roots.degree w b0) := by
        apply FL.group_of_posStreams Tc (SPRC.ZIrred_of_irred_WG G hm.irr) hGcl
          (fun _ (hx : _ ∈ SPRC.leviSub G (RPar.Roots.degree w b0)) => hx.1)
          (SPRC.leviSub_irred hm b0) (SPRC.leviSub_closed hGcl _)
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
        have hst := (SPRC.supported_posRay_sign ht b0 hu.2.1 hne'').1
        rw [hall (a, c') hc'] at hst; omega
      have hP0_eq : SPRC.parabSub G (RPar.Roots.degree w b0) = G :=
        le_antisymm (fun _ hx => hx.1) fun u hu =>
          ⟨hu, fun p' q hpq => (hlev hu).2 p' q hpq.ne⟩
      have hP0_lt : SPRC.parabSub G (RPar.Roots.degree w b0) ≠ G :=
        (hQ'_eq ▸ lt_of_le_of_ne hQ'_le fun heq =>
          hQ_lt.ne (le_antisymm hQG fun y hy => by
            obtain ⟨z, hz, he⟩ := heq.symm ▸ G.mul_mem (G.mul_mem (G.inv_mem hg0G) hy) hg0G
            have : z = y := by have := congrArg (fun u => g0 * u * g0⁻¹) he; simpa [mul_assoc] using this
            exact this ▸ hz)).ne
      exact hP0_lt hP0_eq
    obtain ⟨hN0_u, hN0_m⟩ := SPRC.radical_spec hm hreg hrefl h2 huniq hno2 ht b0
    have hN'_eq : N' = SPRC.radSub G (RPar.Roots.degree w b0) := by
      have hN'_u : N' ≤ SPRC.parabSub G (RPar.Roots.degree w b0) ∧ ResearchSupport.Defs.Ramanujan.C3.ZClosed N' ∧ ResearchSupport.Defs.Ramanujan.C3.ZIrreducible N' ∧
          ResearchSupport.Defs.Ramanujan.C3.NormalIn N' (SPRC.parabSub G (RPar.Roots.degree w b0)) ∧ ∀ x ∈ N', (x.val - 1) ^ n = 0 := by
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · rintro _ ⟨x, hx, rfl⟩; rw [← hQ'_eq]; exact ⟨x, hN_unip.1 hx, rfl⟩
        · intro x hx
          have hxG : x ∈ G := hGcl x fun f hf => hx f fun y ⟨z, hz, hy⟩ => by
            rw [← hy]; exact hf _ (G.mul_mem (G.mul_mem (G.inv_mem hg0G) (hNG hz)) hg0G)
          have hgx : g0 * x * g0⁻¹ ∈ N := hN_unip.2.1 (g0 * x * g0⁻¹) fun f hf => by
            have h0 := hx (MvPolynomial.bind₁ (SPRC.conjVars g0) f) fun y ⟨z, hz, hy⟩ => by
              rw [hent_eq, SPRC.eval_conjVars, show g0 * y * g0⁻¹ = z by rw [← hy]; dsimp; group]
              exact hf z hz
            rwa [hent_eq, SPRC.eval_conjVars] at h0
          exact ⟨g0 * x * g0⁻¹, hgx, by dsimp; group⟩
        · apply (hconn_iff N').mp
          intro f1 f2 hmul
          have h0 : zero N
              (MvPolynomial.bind₁ (SPRC.conjVars g0⁻¹) f1 * MvPolynomial.bind₁ (SPRC.conjVars g0⁻¹) f2) :=
            fun z hz => by
              rw [← map_mul, show pt z = TcV.pt z.val z.inv from rfl, SPRC.eval_conjVars]
              exact hmul _ ⟨z, hz, rfl⟩
          rcases hN_unip.2.2.1 _ _ h0 with h1 | h2'
          · left; rintro _ ⟨z, hz, rfl⟩
            have hz1 := h1 z hz; rwa [show pt z = TcV.pt z.val z.inv from rfl, SPRC.eval_conjVars] at hz1
          · right; rintro _ ⟨z, hz, rfl⟩
            have hz2 := h2' z hz; rwa [show pt z = TcV.pt z.val z.inv from rfl, SPRC.eval_conjVars] at hz2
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
      have hle1 : N' ≤ SPRC.radSub G (RPar.Roots.degree w b0) := hN0_m N' hN'_u
      have hN0_map_u : unip ((SPRC.radSub G (RPar.Roots.degree w b0)).map (MulAut.conj g0).toMonoidHom) := by
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · rintro _ ⟨x, hx, rfl⟩
          have hxQ' : x ∈ Q' := hQ'_eq.symm ▸ SPRC.radSub_le_parabSub _ hx
          obtain ⟨y, hyQ, hy⟩ := hxQ'
          have : (MulAut.conj g0).toMonoidHom x = y := by rw [← hy]; dsimp; group
          exact this ▸ hyQ
        · intro x hx
          have hxG : x ∈ G := hGcl x fun f hf => hx f fun y hy => by
            obtain ⟨z, hz, hy⟩ := hy
            rw [← hy]; exact hf _ (G.mul_mem (G.mul_mem hg0G (SPRC.radSub_le_parabSub _ hz).1) (G.inv_mem hg0G))
          have hgx : g0⁻¹ * x * g0 ∈ SPRC.radSub G (RPar.Roots.degree w b0) :=
            hN0_u.2.1 (g0⁻¹ * x * g0) fun f hf => by
              have h0 := hx (MvPolynomial.bind₁ (SPRC.conjVars g0⁻¹) f) fun y hy => by
                obtain ⟨z, hz, hy⟩ := hy
                rw [show pt y = TcV.pt y.val y.inv from rfl, SPRC.eval_conjVars,
                  show g0⁻¹ * y * (g0⁻¹)⁻¹ = z by rw [← hy]; dsimp; group]
                rw [← hent_eq z]; exact hf z hz
              rwa [show pt x = TcV.pt x.val x.inv from rfl, SPRC.eval_conjVars, ← hent_eq] at h0
          exact ⟨g0⁻¹ * x * g0, hgx, by dsimp; group⟩
        · apply (hconn_iff _).mpr
          intro f1 f2 hf1 hf2
          obtain ⟨z1, hz1, hz1e⟩ := hf1
          obtain ⟨z2, hz2, hz2e⟩ := hf2
          obtain ⟨y1, hy1, rfl⟩ := hz1
          obtain ⟨y2, hy2, rfl⟩ := hz2
          obtain ⟨y, hy, hy1n, hy2n⟩ := hN0_u.2.2.1
            (MvPolynomial.bind₁ (SPRC.conjVars g0) f1)
            (MvPolynomial.bind₁ (SPRC.conjVars g0) f2)
            ⟨y1, hy1, by rwa [hent_eq, SPRC.eval_conjVars, ← hent_eq]⟩
            ⟨y2, hy2, by rwa [hent_eq, SPRC.eval_conjVars, ← hent_eq]⟩
          exact ⟨g0 * y * g0⁻¹, ⟨y, hy, rfl⟩,
            by rwa [hent_eq, SPRC.eval_conjVars, ← hent_eq] at hy1n,
            by rwa [hent_eq, SPRC.eval_conjVars, ← hent_eq] at hy2n⟩
        · intro x hxQ y hy
          obtain ⟨z, hz, rfl⟩ := hy
          have hxq : g0⁻¹ * x * g0 ∈ SPRC.parabSub G (RPar.Roots.degree w b0) := by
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
    have hN0 : ∀ x ∈ G, x ∈ N ↔ g0⁻¹ * x * g0 ∈ SPRC.radSub G (RPar.Roots.degree w b0) := fun x _ => by
      rw [← hN'_eq]
      constructor
      · intro hx; exact ⟨x, hx, by dsimp; group⟩
      · rintro ⟨y, hy, he⟩
        have : y = x := by have := congrArg (fun z => g0 * z * g0⁻¹) he; simpa [mul_assoc] using this
        exact this ▸ hy
    obtain ⟨a0, ha0G, ha0_sep, hQ_a0, hN_a0⟩ :=
      SPRC.find_sep_chart p hS hm b0 hQG hQ_sep hg0G hQ0 hN0
    refine ⟨b0, ⟨a0, ha0G⟩, hb0_ne, (hsep_iff _).mpr ha0_sep, fun x hxG => ?_⟩
    have haxG : a0⁻¹ * x * a0 ∈ G := G.mul_mem (G.mul_mem (G.inv_mem ha0G) hxG) ha0G
    exact ⟨(hQ_a0 x hxG).trans (Iff.intro (fun h' => h'.2) (fun h' => ⟨haxG, h'⟩)),
           (hN_a0 x hxG).trans (Iff.intro (fun h' => h'.2) (fun h' => ⟨haxG, h'⟩))⟩
  · -- Reverse direction (←)
    rintro ⟨b, ⟨a, haG⟩, hb_ne, ha_sep, hQN⟩
    let e := RPar.Roots.degree w b
    let P0 := SPRC.parabSub G e
    let N0 := SPRC.radSub G e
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
    have hQ_lt : Q < G := lt_of_le_of_ne hQG fun heq => (SPRC.parabolic_proper hm hrefl h2 hb_ne).ne
      (le_antisymm (fun _ hx => hx.1) fun y hy =>
        (hQN (a * y * a⁻¹) (G.mul_mem (G.mul_mem haG hy) (G.inv_mem haG))).1.mp
          (heq.symm ▸ G.mul_mem (G.mul_mem haG hy) (G.inv_mem haG)) |> fun hP =>
          ⟨hy, by
            change P e (a.inv * (a.val * y.val * a.inv) * a.val) at hP
            rwa [hconj_cancel] at hP⟩)
    have hQ_cl : closed Q := fun x hx => by
      have hxG : x ∈ G := hGcl x fun f hf => hx f fun y hy => hf y (hQG hy)
      have hax : a⁻¹ * x * a ∈ P0 := SPRC.parabSub_closed hGcl e (a⁻¹ * x * a) fun f hf => by
        have h0 := hx (MvPolynomial.bind₁ (SPRC.conjVars a⁻¹) f) fun y hy => by
          rw [show pt y = TcV.pt y.val y.inv from rfl, SPRC.eval_conjVars]
          rw [hQ_eq] at hy
          obtain ⟨z, hz, he⟩ := hy
          have : a⁻¹ * y * a = z := by rw [← he]; dsimp; group
          rw [← hent_eq]; exact hf _ (this ▸ hz)
        rwa [show pt x = TcV.pt x.val x.inv from rfl, SPRC.eval_conjVars, ← hent_eq] at h0
      rw [hQ_eq]; exact ⟨a⁻¹ * x * a, hax, by dsimp; group⟩
    have hQ_sep : ∀ f, zero Q f → f ∈ Ideal.span {q | zero Q q ∧ ∀ i, IsSeparable F (q.coeff i)} := by
      rw [hQ_eq]
      exact SPRC.sep_ideal_conj ((hsep_iff _).mp ha_sep)
        (SPRC.sep_ideal_of_int_cut p hS fun _ => Iff.rfl)
    have hD0_ex : ∃ D₀ : Subgroup (M B n)ˣ, D₀ ≤ Q ∧ solv D₀ ∧ ∀ H, solv H → D₀ ≤ H → H = D₀ := by
      obtain ⟨D0', hD0'P, hD0'b⟩ := SPRC.parabolic_has_borel hm hrefl h2 hreg ht b
      let D₀ := D0'.map (MulAut.conj a).toMonoidHom
      have hD0_le_Q : D₀ ≤ Q := by
        rw [hQ_eq]; rintro _ ⟨x, hx, rfl⟩; exact ⟨x, hD0'P hx, rfl⟩
      have hD0_solv : solv D₀ := by
        refine ⟨?_, ?_, ?_, ?_⟩
        · rintro _ ⟨x, hx, rfl⟩; exact G.mul_mem (G.mul_mem haG (hD0'b.1 hx)) (G.inv_mem haG)
        · intro x hx
          have hax : a⁻¹ * x * a ∈ D0' := hD0'b.2.1 (a⁻¹ * x * a) fun f hf => by
            have h0 := hx (MvPolynomial.bind₁ (SPRC.conjVars a⁻¹) f) fun _ ⟨z, hz, he⟩ => by
              rw [show pt _ = TcV.pt _ _ from rfl, SPRC.eval_conjVars,
                show a⁻¹ * _ * (a⁻¹)⁻¹ = z by rw [← he]; dsimp; group, ← hent_eq]
              exact hf z hz
            rwa [show pt x = TcV.pt x.val x.inv from rfl, SPRC.eval_conjVars, ← hent_eq] at h0
          exact ⟨a⁻¹ * x * a, hax, by dsimp; group⟩
        · apply (hconn_iff D₀).mpr
          intro f1 f2 ⟨y1, hy1, hy1e⟩ ⟨y2, hy2, hy2e⟩
          obtain ⟨z1, hz1, rfl⟩ := hy1
          obtain ⟨z2, hz2, rfl⟩ := hy2
          obtain ⟨z, hz, hz1e, hz2e⟩ := hD0'b.2.2.1
            (MvPolynomial.bind₁ (SPRC.conjVars a) f1)
            (MvPolynomial.bind₁ (SPRC.conjVars a) f2)
            ⟨z1, hz1, by rwa [hent_eq, SPRC.eval_conjVars, ← hent_eq]⟩
            ⟨z2, hz2, by rwa [hent_eq, SPRC.eval_conjVars, ← hent_eq]⟩
          exact ⟨a * z * a⁻¹, ⟨z, hz, rfl⟩,
            by rwa [hent_eq, SPRC.eval_conjVars, ← hent_eq] at hz1e,
            by rwa [hent_eq, SPRC.eval_conjVars, ← hent_eq] at hz2e⟩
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
            have h0 := hx (MvPolynomial.bind₁ (SPRC.conjVars a) f) fun _ ⟨z, hz, he⟩ => by
              rw [show pt _ = TcV.pt _ _ from rfl, SPRC.eval_conjVars,
                show a * _ * a⁻¹ = z by rw [← he]; dsimp; group]
              exact hf z hz
            rwa [show pt x = TcV.pt x.val x.inv from rfl, SPRC.eval_conjVars] at h0
          exact ⟨a * x * a⁻¹, hax, by dsimp; group⟩
        · intro f1 f2 hmul
          have h0 : zero H
              (MvPolynomial.bind₁ (SPRC.conjVars a⁻¹) f1 * MvPolynomial.bind₁ (SPRC.conjVars a⁻¹) f2) :=
            fun z hz => by
              rw [← map_mul, show pt z = TcV.pt z.val z.inv from rfl, SPRC.eval_conjVars]
              exact hmul _ ⟨z, hz, rfl⟩
          rcases hHs.2.2.1 _ _ h0 with h1 | h2'
          · left; rintro _ ⟨z, hz, rfl⟩
            have hz1 := h1 z hz; rwa [show pt z = TcV.pt z.val z.inv from rfl, SPRC.eval_conjVars] at hz1
          · right; rintro _ ⟨z, hz, rfl⟩
            have hz2 := h2' z hz; rwa [show pt z = TcV.pt z.val z.inv from rfl, SPRC.eval_conjVars] at hz2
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
    obtain ⟨hN0_u, hN0_m⟩ := SPRC.radical_spec hm hreg hrefl h2 huniq hno2 ht b
    have hN_u : unip N := by
      rw [hN_eq]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rintro _ ⟨x, hx, rfl⟩; rw [hQ_eq]; exact ⟨x, hN0_u.1 hx, rfl⟩
      · intro x hx
        have hax : a⁻¹ * x * a ∈ N0 := hN0_u.2.1 (a⁻¹ * x * a) fun f hf => by
          have h0 := hx (MvPolynomial.bind₁ (SPRC.conjVars a⁻¹) f) fun y hy => by
            obtain ⟨z, hz, he⟩ := hy
            rw [show pt y = TcV.pt y.val y.inv from rfl, SPRC.eval_conjVars,
              show a⁻¹ * y * (a⁻¹)⁻¹ = z by rw [← he]; dsimp; group, ← hent_eq]
            exact hf z hz
          rwa [show pt x = TcV.pt x.val x.inv from rfl, SPRC.eval_conjVars, ← hent_eq] at h0
        exact ⟨a⁻¹ * x * a, hax, by dsimp; group⟩
      · apply (hconn_iff _).mpr
        intro f1 f2 ⟨y1, hy1, hy1e⟩ ⟨y2, hy2, hy2e⟩
        obtain ⟨z1, hz1, rfl⟩ := hy1
        obtain ⟨z2, hz2, rfl⟩ := hy2
        obtain ⟨z, hz, hz1e, hz2e⟩ := hN0_u.2.2.1
          (MvPolynomial.bind₁ (SPRC.conjVars a) f1)
          (MvPolynomial.bind₁ (SPRC.conjVars a) f2)
          ⟨z1, hz1, by rwa [hent_eq, SPRC.eval_conjVars, ← hent_eq]⟩
          ⟨z2, hz2, by rwa [hent_eq, SPRC.eval_conjVars, ← hent_eq]⟩
        exact ⟨a * z * a⁻¹, ⟨z, hz, rfl⟩,
          by rwa [hent_eq, SPRC.eval_conjVars, ← hent_eq] at hz1e,
          by rwa [hent_eq, SPRC.eval_conjVars, ← hent_eq] at hz2e⟩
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
      have hH'_u : H' ≤ P0 ∧ ResearchSupport.Defs.Ramanujan.C3.ZClosed H' ∧ ResearchSupport.Defs.Ramanujan.C3.ZIrreducible H' ∧
          ResearchSupport.Defs.Ramanujan.C3.NormalIn H' P0 ∧ ∀ x ∈ H', (x.val - 1) ^ n = 0 := by
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · rintro _ ⟨x, hx, rfl⟩
          have hxQ := hHu.1 hx; rw [hQ_eq] at hxQ
          obtain ⟨xq, hxq, he⟩ := hxQ
          have : (MulAut.conj a⁻¹).toMonoidHom x = xq := by rw [← he]; dsimp; group
          exact this ▸ hxq
        · intro x hx
          have hax : a * x * a⁻¹ ∈ H := hHu.2.1 (a * x * a⁻¹) fun f hf => by
            have h0 := hx (MvPolynomial.bind₁ (SPRC.conjVars a) f) fun y hy => by
              obtain ⟨z, hz, he⟩ := hy
              rw [hent_eq, SPRC.eval_conjVars, show a * y * a⁻¹ = z by rw [← he]; dsimp; group]
              exact hf z hz
            rwa [hent_eq, SPRC.eval_conjVars] at h0
          exact ⟨a * x * a⁻¹, hax, by dsimp; group⟩
        · apply (hconn_iff H').mp
          intro f1 f2 hmul
          have h0 : zero H
              (MvPolynomial.bind₁ (SPRC.conjVars a⁻¹) f1 * MvPolynomial.bind₁ (SPRC.conjVars a⁻¹) f2) :=
            fun z hz => by
              rw [← map_mul, show pt z = TcV.pt z.val z.inv from rfl, SPRC.eval_conjVars]
              exact hmul _ ⟨z, hz, rfl⟩
          rcases hHu.2.2.1 _ _ h0 with h1 | h2'
          · left; rintro _ ⟨z, hz, rfl⟩
            have hz1 := h1 z hz; rwa [show pt z = TcV.pt z.val z.inv from rfl, SPRC.eval_conjVars] at hz1
          · right; rintro _ ⟨z, hz, rfl⟩
            have hz2 := h2' z hz; rwa [show pt z = TcV.pt z.val z.inv from rfl, SPRC.eval_conjVars] at hz2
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
    exact ⟨hQ_lt, hQ_cl, hQ_sep, hD0_ex, hN_u, hN_m⟩
