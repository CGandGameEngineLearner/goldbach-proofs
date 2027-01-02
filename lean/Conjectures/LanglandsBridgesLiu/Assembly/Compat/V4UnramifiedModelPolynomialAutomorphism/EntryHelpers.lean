-- Adapted from community proof Conjectures.LanglandsBridges.V4UnramifiedModelPolynomialAutomorphism.EntryHelpers.
-- Source revision afe1fd20889241f6745a09889971c369bf0420c9, original SHA256 85ab8e9a0a66bf7c9fad2608f27836d59e2fc42883ccb9380596357bbd1e8271.
-- Adjusted import paths for the LiuV4 assembly. Uses the compatible version from the joint replay.
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4UnramifiedModelPolynomialAutomorphism.TorusConj
import Conjectures.LanglandsBridges.Assembly.LiuV4.Compat.V4DualPinnedPolynomialActions.Stage2

namespace V4UMPA
noncomputable section
open MvPolynomial ResearchSupport.Defs.Ramanujan.PinOnlyC3

/-- Transport reductivity (no nontrivial normal unipotent subgroup) across an abstract group
isomorphism in characteristic `p` using Frobenius `p`-powers and minimal polynomials. -/
theorem red_transport_charp {E : Type} [Field E] {p n m : ℕ} [Fact p.Prime] [CharP E p]
    {G₁ : Subgroup (Matrix (Fin n) (Fin n) E)ˣ}
    {G₂ : Subgroup (Matrix (Fin m) (Fin m) E)ˣ}
    (φ : G₁ ≃* G₂)
    (hG₁_red : ∀ N : Subgroup G₁, N.Normal → (∀ g ∈ N, (g.val.val - 1) ^ n = 0) → N = ⊥) :
    ∀ N : Subgroup G₂, N.Normal → (∀ g ∈ N, (g.val.val - 1) ^ m = 0) → N = ⊥ := by
  intro N hN hu
  have hp : p.Prime := Fact.out
  obtain ⟨s, hs⟩ : ∃ s : ℕ, m ≤ p ^ s := ⟨m, (Nat.lt_pow_self hp.one_lt).le⟩
  have hN1 : (N.comap φ.toMonoidHom).Normal := hN.comap φ.toMonoidHom
  have hu1 : ∀ g ∈ N.comap φ.toMonoidHom, (g.val.val - 1) ^ n = 0 := by
    intro g hg
    have hgm : ((φ g).val.val - 1) ^ m = 0 := hu (φ g) hg
    have hgps : ((φ g).val.val - 1) ^ (p ^ s) = 0 := by
      rw [← Nat.add_sub_of_le hs, pow_add, hgm, zero_mul]
    have hpow_sub : ∀ {r : ℕ} (M : Matrix (Fin r) (Fin r) E),
        (M - 1) ^ (p ^ s) = M ^ (p ^ s) - 1 := fun {r} M => by
      have h : (Polynomial.X - (1 : Polynomial E)) ^ (p ^ s) = Polynomial.X ^ (p ^ s) - 1 := by
        simpa [one_pow] using sub_pow_char_pow (R := Polynomial E) Polynomial.X 1 (p := p) s
      simpa using congrArg (Polynomial.aeval M) h
    have hfg : (φ g) ^ (p ^ s) = 1 := by
      apply Subtype.ext; apply Units.ext
      have hsub := hpow_sub (φ g).val.val
      rw [hsub] at hgps
      change (φ g).val.val ^ (p ^ s) = 1
      exact sub_eq_zero.mp hgps
    have hg1 : g ^ (p ^ s) = 1 := φ.injective (by rw [map_pow, hfg, map_one])
    have hg_ps : (g.val.val - 1) ^ (p ^ s) = 0 := by
      have hsub := hpow_sub g.val.val
      rw [hsub, show g.val.val ^ (p ^ s) = 1 from congrArg (fun x : G₁ => x.val.val) hg1, sub_self]
    have hdvd : minpoly E (g.val.val - 1) ∣ (Polynomial.X : Polynomial E) ^ (p ^ s) :=
      minpoly.dvd E (g.val.val - 1) (by simpa using hg_ps)
    have hmon : (minpoly E (g.val.val - 1)).Monic :=
      minpoly.monic (Algebra.IsIntegral.isIntegral _)
    obtain ⟨k, _, hk⟩ := (dvd_prime_pow (Polynomial.prime_X (R := E)) (p ^ s)).mp hdvd
    have hmin_eq : minpoly E (g.val.val - 1) = Polynomial.X ^ k := by
      rcases hk with ⟨u, hu'⟩
      exact (Polynomial.eq_of_monic_of_associated hmon (Polynomial.monic_X_pow k) ⟨u, hu'⟩)
    have hdeg : k ≤ n := by
      have h1 : (minpoly E (g.val.val - 1)).natDegree ≤ (Matrix.charpoly (g.val.val - 1)).natDegree :=
        Polynomial.natDegree_le_of_dvd (minpoly.dvd E _ (Matrix.aeval_self_charpoly _))
          (Matrix.charpoly_monic _).ne_zero
      rw [hmin_eq, Polynomial.natDegree_X_pow, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at h1
      exact h1
    have hpowk : (g.val.val - 1) ^ k = 0 := by
      have := minpoly.aeval E (g.val.val - 1)
      rwa [hmin_eq, map_pow, Polynomial.aeval_X] at this
    rw [show (g.val.val - 1) ^ n = (g.val.val - 1) ^ k * (g.val.val - 1) ^ (n - k) by
      rw [← pow_add, Nat.add_sub_of_le hdeg], hpowk, zero_mul]
  have hbot := hG₁_red _ hN1 hu1
  ext y; constructor
  · intro hy
    have hmem : φ.symm y ∈ N.comap φ.toMonoidHom := by
      change φ (φ.symm y) ∈ N; rwa [MulEquiv.apply_symm_apply]
    rw [hbot] at hmem
    have : φ.symm y = 1 := hmem
    rw [← φ.apply_symm_apply y, this, map_one]; exact Subgroup.one_mem _
  · intro hy; rw [Subgroup.mem_bot.mp hy]; exact N.one_mem

private lemma eval_eval₂_C' {K : Type} [Field K] {σ τ : Type}
    (g : τ → MvPolynomial σ K) (x : σ → K) (p : MvPolynomial τ K) :
    eval x (eval₂ C g p) = eval (fun t => eval x (g t)) p := by
  have h := MvPolynomial.hom_eval₂ p C (eval x) g
  rwa [show (eval x).comp C = RingHom.id K from RingHom.ext fun r => by simp] at h

/-- Transport irreducibility (`vanIdeal` prime) across a bi-polynomial isomorphism. -/
theorem irred_transport_bipoly {E : Type} [Field E] {n m : ℕ}
    {G₁ : Subgroup (Matrix (Fin n) (Fin n) E)ˣ}
    {G₂ : Subgroup (Matrix (Fin m) (Fin m) E)ˣ}
    (φ : G₁ ≃* G₂)
    (f_E : Bool × Fin m × Fin m → MvPolynomial (Bool × Fin n × Fin n) E)
    (hf_eq : ∀ (x : G₁) i, matPt (φ x).val i = eval (matPt x.val) (f_E i))
    (hG₁_irr : ∀ a b, a * b ∈ vanIdeal G₁ → a ∈ vanIdeal G₁ ∨ b ∈ vanIdeal G₁) :
    ∀ a b, a * b ∈ vanIdeal G₂ → a ∈ vanIdeal G₂ ∨ b ∈ vanIdeal G₂ := by
  intro a b hab
  have h1 : (eval₂ C f_E a) * (eval₂ C f_E b) ∈ vanIdeal G₁ := fun x hx => by
    have := hab (φ ⟨x, hx⟩).val (φ ⟨x, hx⟩).2
    rw [eval_mul, eval_eval₂_C', eval_eval₂_C', ← eval_mul]
    have harg : (fun i => eval (matPt x) (f_E i)) = matPt (φ ⟨x, hx⟩).val :=
      funext fun i => (hf_eq ⟨x, hx⟩ i).symm
    rw [harg]; exact this
  rcases hG₁_irr _ _ h1 with ha | hb
  · left; intro y hy
    have h := ha (φ.symm ⟨y, hy⟩).val (φ.symm ⟨y, hy⟩).2
    rw [eval_eval₂_C'] at h
    have harg : (fun i => eval (matPt (φ.symm ⟨y, hy⟩).val) (f_E i)) = matPt y :=
      funext fun i => (hf_eq (φ.symm ⟨y, hy⟩) i).symm.trans (by rw [MulEquiv.apply_symm_apply])
    rwa [harg] at h
  · right; intro y hy
    have h := hb (φ.symm ⟨y, hy⟩).val (φ.symm ⟨y, hy⟩).2
    rw [eval_eval₂_C'] at h
    have harg : (fun i => eval (matPt (φ.symm ⟨y, hy⟩).val) (f_E i)) = matPt y :=
      funext fun i => (hf_eq (φ.symm ⟨y, hy⟩) i).symm.trans (by rw [MulEquiv.apply_symm_apply])
    rwa [harg] at h

/-- Rescale a `RootMap` by a nonzero scalar `s : Kˣ`. -/
theorem rootMap_scale {K : Type} [Field K] {m r : ℕ}
    {G : Subgroup (Matrix (Fin m) (Fin m) K)ˣ}
    {T : TorusChart r G} {a : Weight r} {U : K → G}
    (hU : RootMap T G a (fun x => (U x).val)) (s : Kˣ) :
    RootMap T G a (fun x => (U ((s : K) * x)).val) :=
  ⟨hU.1, by simp [hU.2.1],
   fun x y => by simp only [mul_add]; exact hU.2.2.1 _ _,
   fun x => (U _).2,
   fun i j => by
     obtain ⟨p, hp⟩ := hU.2.2.2.2.1 i j
     exact ⟨p.comp (Polynomial.C (s : K) * Polynomial.X), fun x => by
       rw [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
       exact hp _⟩,
   by
     obtain ⟨q, hq⟩ := hU.2.2.2.2.2.1
     exact ⟨C (s⁻¹ : Kˣ).val * q, fun x => by
       simp only [map_mul, eval_C]
       rw [hq ((s : K) * x), ← mul_assoc, s.inv_mul, one_mul]⟩,
   fun t x => by
     dsimp only
     rw [show (s : K) * ((wtEval a t : K) * x) = (wtEval a t : K) * ((s : K) * x) by ring]
     exact hU.2.2.2.2.2.2 t _⟩

/-- Rescale a `PinRigidity.Ray` by a nonzero scalar `s : Kˣ`. -/
theorem ray_scale {K : Type} [Field K] {m : ℕ}
    {G : Subgroup (Matrix (Fin m) (Fin m) K)ˣ} {Tset : Set G} {U : K → G}
    (hR : PinRigidity.Ray Tset U) (s : Kˣ) :
    PinRigidity.Ray Tset (fun x => U ((s : K) * x)) :=
  ⟨by simp [hR.zero],
   hR.poly.elim fun P hP => ⟨fun z => (P z).eval₂ C (fun _ => C (s : K) * X ()), fun t z => by
     have h := hP (fun _ => (s : K) * t ()) z
     simpa [eval_eval₂_C'] using h⟩,
   fun a ha => by
     obtain ⟨t, ht, hsc⟩ := hR.scales a ha
     exact ⟨t, ht, fun x => by
       dsimp only
       rw [show (s : K) * (a * x) = a * ((s : K) * x) by ring]
       exact hsc _⟩,
   fun W hW0 hWp hWs => by
     have hWs' : ∀ t ∈ Tset, ∀ a : K, PinRigidity.Scales U t a → PinRigidity.Scales W t a :=
       fun t ht a hsc => hWs t ht a fun x => by
         dsimp only
         rw [show (s : K) * (a * x) = a * ((s : K) * x) by ring]
         exact hsc _
     obtain ⟨c, hc⟩ := hR.full W hW0 hWp hWs'
     exact ⟨(s⁻¹ : Kˣ).val * c, by simpa [← mul_assoc, s.mul_inv] using hc⟩⟩

/-- Rescale a `PinFlag.FullPair` by `(s, s⁻¹)` — preserves `turn`, `ratio`, `exchange`, `readpos`, `reflect`. -/
theorem fullPair_scale {K : Type} [Field K] {m r : ℕ}
    {G : Subgroup (Matrix (Fin m) (Fin m) K)ˣ}
    {T : TorusChart r G} {w : Fin m → Fin r → ℤ}
    {a b : Fin r → ℤ} {Y : Matrix (Fin m) (Fin m) K} {U V : K → G}
    (hFP : PinFlag.FullPair T w a b Y U V) (s : Kˣ) :
    PinFlag.FullPair T w a b ((s : K) • Y)
      (fun x => U ((s : K) * x)) (fun x => V ((s⁻¹ : Kˣ).val * x)) := by
  have hturn_eq : ∀ q : Kˣ,
      PinTurns.turn (fun x => U ((s : K) * x)) (fun x => V ((s⁻¹ : Kˣ).val * x)) q =
        PinTurns.turn U V (s * q) := fun q => by
    simp only [PinTurns.turn, Units.val_mul]
    have hinv : ((s * q : Kˣ)⁻¹ : Kˣ).val = (s⁻¹ : Kˣ).val * (q⁻¹ : Kˣ).val := by
      simp [mul_inv_rev, mul_comm]
    rw [show (s⁻¹ : Kˣ).val * -((q : K)⁻¹) = -(((s : K) * (q : K))⁻¹) by
      rw [mul_inv, Units.val_inv_eq_inv_val]; ring]
  refine ⟨rootMap_scale hFP.pos s, rootMap_scale hFP.neg s⁻¹,
    ⟨ray_scale hFP.data.pos s, ray_scale hFP.data.neg s⁻¹, ?_, hFP.data.torus, ?_, ?_⟩,
    hFP.pair, ?_, ?_⟩
  · obtain ⟨P, hP, hj⟩ := hFP.data.start
    refine ⟨fun i => (P i).eval₂ C (fun _ => C (s : K) * X ()), fun t i => ?_, fun i => ?_⟩
    · have h := hP (fun _ => (s : K) * t ()) i
      simpa [eval_eval₂_C'] using h
    · have h1 : Orbit4.jet (0 : Unit → K) 1 ((P i).eval₂ C (fun _ => C (s : K) * X ())) =
          (s : K) * Orbit4.jet (0 : Unit → K) 1 (P i) := by
        have hp_c : ∀ (q : MvPolynomial Unit K),
            Orbit4.jet (0 : Unit → K) 1 (q.eval₂ C (fun _ => C (s : K) * X ())) =
              (s : K) * Orbit4.jet (0 : Unit → K) 1 q := fun q => by
          have he1 : ∀ r : MvPolynomial Unit K,
              Orbit4.jet (0 : Unit → K) 1 r = (eval₂Hom Polynomial.C (fun _ => Polynomial.X) r).coeff 1 := fun r => by
            simp [Orbit4.jet, eval₂Hom]
          have hcomp : eval₂Hom Polynomial.C (fun _ => Polynomial.X) (q.eval₂ C (fun _ => C (s : K) * X ())) =
              eval₂Hom Polynomial.C (fun _ => Polynomial.C (s : K) * Polynomial.X) q := by
            have h := MvPolynomial.hom_eval₂ q C (eval₂Hom Polynomial.C (fun _ => Polynomial.X))
              (fun _ => C (s : K) * X ())
            simpa [show (eval₂Hom Polynomial.C (fun _ => Polynomial.X)).comp C = Polynomial.C from
              RingHom.ext fun r => by simp] using h
          rw [he1, he1, hcomp]
          have hmain : ∀ r : MvPolynomial Unit K,
              (eval₂Hom Polynomial.C (fun _ => Polynomial.C (s : K) * Polynomial.X) r).coeff 1 =
                (s : K) * (eval₂Hom Polynomial.C (fun _ => Polynomial.X) r).coeff 1 := fun r => by
            induction r using MvPolynomial.induction_on with
            | C c => simp
            | add a b ha hb => rw [map_add, map_add, Polynomial.coeff_add, Polynomial.coeff_add, ha, hb, mul_add]
            | mul_X a u ha =>
              cases u
              have hc0 : (eval₂Hom Polynomial.C (fun _ => Polynomial.C (s : K) * Polynomial.X) a).coeff 0 =
                  (eval₂Hom Polynomial.C (fun _ => Polynomial.X) a).coeff 0 := by
                rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_zero_eq_eval_zero]
                have hhom := MvPolynomial.hom_eval₂ a Polynomial.C (Polynomial.evalRingHom 0)
                have h1 := hhom (fun _ => Polynomial.C (s : K) * Polynomial.X)
                have h2 := hhom (fun _ => Polynomial.X)
                simp only [Polynomial.coe_evalRingHom, show (Polynomial.evalRingHom (0 : K)).comp Polynomial.C =
                  RingHom.id K from RingHom.ext fun r => by simp] at h1 h2
                rw [show (eval₂Hom Polynomial.C (fun _ => Polynomial.C (s : K) * Polynomial.X) a).eval 0 = _ from h1,
                  show (eval₂Hom Polynomial.C (fun _ => Polynomial.X) a).eval 0 = _ from h2]
                simp
              rw [map_mul, eval₂Hom_X', map_mul, eval₂Hom_X',
                show eval₂Hom Polynomial.C (fun _ => Polynomial.C (s : K) * Polynomial.X) a *
                    (Polynomial.C (s : K) * Polynomial.X) =
                  (Polynomial.C (s : K) * eval₂Hom Polynomial.C (fun _ => Polynomial.C (s : K) * Polynomial.X) a) *
                    Polynomial.X by ring,
                Polynomial.coeff_mul_X, Polynomial.coeff_C_mul, Polynomial.coeff_mul_X, hc0]
          exact hmain q
        exact hp_c (P i)
      rw [h1, hj i]; rcases i with ⟨bl, r0, c0⟩; cases bl <;> simp [Orbit4.dir]
  · intro x y z hz
    have h := hFP.data.exchange ((s : K) * x) ((s⁻¹ : Kˣ).val * y) z (by
      rw [hz]; congr 1
      calc x * y = ((s : K) * (s⁻¹ : Kˣ).val) * (x * y) := by rw [s.mul_inv, one_mul]
        _ = (s : K) * x * ((s⁻¹ : Kˣ).val * y) := by ring)
    simpa [mul_div_assoc] using h
  · intro x y u v z z' h
    have h1 := hFP.data.readpos ((s⁻¹ : Kˣ).val * x) ((s : K) * y) ((s⁻¹ : Kˣ).val * u) ((s : K) * v) z z' h
    exact mul_left_cancel₀ s.ne_zero h1
  · intro q t
    rw [hturn_eq q, hturn_eq t, hFP.ratio (s * q) (s * t)]
    congr 2; simp only [div_eq_mul_inv, mul_inv_rev]
    rw [show s * q * (t⁻¹ * s⁻¹) = q * t⁻¹ * (s * s⁻¹) by ac_rfl, mul_inv_cancel, mul_one]
  · intro q t
    rw [hturn_eq q]; exact hFP.reflect (s * q) t

/-- Given `hFP : FullPair T w α β u U V` and `u i₀ j₀ ≠ 0`, show `(U x).val.val i₀ j₀ = u i₀ j₀ * x`. -/
theorem rootMap_entry_linear {K : Type} [Field K] [IsAlgClosed K] {m r : ℕ}
    {G : Subgroup (Matrix (Fin m) (Fin m) K)ˣ} {T : TorusChart r G}
    {w : Fin m → Fin r → ℤ} {α : Fin r → ℤ} {u : Matrix (Fin m) (Fin m) K}
    {U : K → G} (ht : ∀ t, (T.t t).val = torUnit w t)
    (hU : RootMap T G α (fun x => (U x).val))
    (hinit : PinRigidity.Initial U u)
    {i₀ j₀ : Fin m} (_hu_ne : u i₀ j₀ ≠ 0) (hw : w i₀ - w j₀ = α) :
    ∀ x : K, (U x).val.val i₀ j₀ = u i₀ j₀ * x := by
  classical
  obtain ⟨p, hp_ev, hp_wt⟩ := rootMap_poly_equivariant ht hU
  have hp0 : p.val.map (Polynomial.eval 0) = 1 := by
    simpa using congrArg Units.val ((hp_ev 0).trans hU.2.1)
  have hp_ne : ∃ x : K, p.val.map (Polynomial.eval x) ≠ 1 :=
    ⟨1, fun h1 => by
      obtain ⟨q, hq⟩ := hU.2.2.2.2.2.1
      have h01 : (1 : K) = 0 := (hq 1).symm.trans (by
        have h1' : (fun b : Fin m × Fin m => ((U 1).val).val b.1 b.2) =
            fun b => ((U 0).val).val b.1 b.2 := by
          rw [show ((U 1).val).val = 1 from (congrArg Units.val (hp_ev 1)).symm.trans h1,
            show ((U 0).val).val = 1 from congrArg Units.val hU.2.1]
        simpa [h1'] using hq 0)
      exact one_ne_zero h01⟩
  have htriv : Valuation K (WithZero (Multiplicative ℤ)) :=
    { toFun := fun x => if x = 0 then 0 else 1
      map_zero' := ite_eq_left rfl
      map_one' := ite_eq_right one_ne_zero
      map_mul' := fun a b => by
        by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [ha, hb]
      map_add_le_max' := fun a b => by
        by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> by_cases hab : a + b = 0 <;> simp [ha, hb, hab] }
  have hwt := (scale_poly_unit_to_oe htriv
    w α hU.1 p hp0 hp_ne hp_wt).1
  have hsup : ∀ d ∈ (p.val i₀ j₀).support, d = 1 := fun d hd => by
    have hd_w := (hwt i₀ j₀ d (Polynomial.mem_support_iff.mp hd)).1
    rw [hw] at hd_w
    have : ((d : ℤ) - 1) • α = 0 := by rw [sub_smul, one_smul]; exact sub_eq_zero.mpr hd_w.symm
    have := (smul_eq_zero.mp this).resolve_right hU.1; omega
  have hpoly : p.val i₀ j₀ = Polynomial.C ((p.val i₀ j₀).coeff 1) * Polynomial.X := by
    ext d; by_cases hd1 : d = 1
    · subst hd1; simp
    · simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_of_ne_one hd1, mul_zero]
      by_contra hne; exact hd1 (hsup d (Polynomial.mem_support_iff.mpr hne))
  have hc1 : (p.val i₀ j₀).coeff 1 = u i₀ j₀ := by
    obtain ⟨P, hP, hj⟩ := hinit
    have heq_p : eval₂ Polynomial.C (fun _ => Polynomial.X) (P (true, i₀, j₀)) = p.val i₀ j₀ :=
      Polynomial.funext fun x => by
        have h1 := hP (fun _ => x) (true, i₀, j₀)
        have h2 := congrArg (fun M : (Matrix (Fin m) (Fin m) K)ˣ => M.val i₀ j₀) (hp_ev x)
        have hL : (eval₂ Polynomial.C (fun _ => Polynomial.X) (P (true, i₀, j₀))).eval x =
            eval (fun _ => x) (P (true, i₀, j₀)) := by
          have := MvPolynomial.hom_eval₂ (P (true, i₀, j₀)) Polynomial.C (Polynomial.evalRingHom x)
            (fun _ => Polynomial.X)
          simpa [Polynomial.coe_evalRingHom,
            show (Polynomial.evalRingHom x).comp Polynomial.C = RingHom.id K from
              RingHom.ext fun r => by simp] using this
        rw [hL]; exact h1.trans h2.symm
    have hjd := hj (true, i₀, j₀)
    have hjd' : (eval₂ Polynomial.C (fun _ => Polynomial.X) (P (true, i₀, j₀))).coeff 1 = u i₀ j₀ := by
      simpa [Orbit4.jet, Orbit4.dir] using hjd
    rwa [heq_p] at hjd'
  intro x
  have h := congrArg (fun M : (Matrix (Fin m) (Fin m) K)ˣ => M.val i₀ j₀) (hp_ev x)
  rw [← h]; change (p.val i₀ j₀).eval x = u i₀ j₀ * x
  rw [hpoly, hc1, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]

/-- Construct a uniform simple-root set `Δ` depending ONLY on `(R, v_H)` so that
`G₁`, `G₁E`, `G₁k`, `G₂'`, and `R₂` all share the exact same `Δ` and `H = PinHeight.height v_H`. -/
theorem exists_uniform_delta {r : ℕ} (R : Finset ((Fin r → ℤ) × (Fin r → ℤ)))
    (hR_ne : ∀ p ∈ R, p.1 ≠ 0) :
    ∃ (v_H : Fin r → ℤ),
      let H := PinHeight.height v_H
      let Δ := (PinHeight.chosen R v_H).image Prod.fst
      (∀ p ∈ R, PinCheck.dot p.1 v_H ≠ 0) ∧
      (∀ x ∈ Δ, ∃ y, (x, y) ∈ R) ∧
      (∀ {K : Type} [Field K] [IsAlgClosed K] {m : ℕ}
        {G : Subgroup (Matrix (Fin m) (Fin m) K)ˣ} {w : Fin m → Fin r → ℤ}
        {T : TorusChart r G} (_hM : PinBundle.Model G w R) (_ht : ∀ t, (T.t t).val = torUnit w t),
        (∀ x, Positive T G x → H x ≠ 0) ∧
        (∀ x, x ∈ Δ ↔ FL.extreme (PinHeight.chamber T H) x)) := by
  classical
  let eR : Fin R.card ≃ R := (Fintype.equivFinOfCardEq (Fintype.card_coe R)).symm
  let wR : Fin (R.card + 1) → Fin r → ℤ := fun i =>
    if h : i.val < R.card then (eR ⟨i.val, h⟩).1.1 else 0
  obtain ⟨v_H, hv_H⟩ := exists_sep_vec wR
  have hne : ∀ p ∈ R, PinCheck.dot p.1 v_H ≠ 0 := fun p hp h0 => by
    let idx : Fin (R.card + 1) := ⟨(eR.symm ⟨p, hp⟩).val, Nat.lt_succ_of_lt (eR.symm ⟨p, hp⟩).isLt⟩
    let zidx : Fin (R.card + 1) := ⟨R.card, Nat.lt_succ_self R.card⟩
    have h1 : (∑ a : Fin r, wR idx a * v_H a) = ∑ a : Fin r, wR zidx a * v_H a := by
      have hidx : wR idx = p.1 := by simp [wR, idx, (eR.symm ⟨p, hp⟩).isLt]
      have hzidx : wR zidx = 0 := by simp [wR, zidx]
      rw [hidx, hzidx]; simpa [PinCheck.dot] using h0
    have heq := (hv_H idx zidx).mp h1
    have hidx : wR idx = p.1 := by simp [wR, idx, (eR.symm ⟨p, hp⟩).isLt]
    have hzidx : wR zidx = 0 := by simp [wR, zidx]
    rw [hidx, hzidx] at heq
    exact hR_ne p hp heq
  refine ⟨v_H, hne, ?_, ?_⟩
  · intro x hx
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hx
    exact ⟨b, (Finset.mem_filter.mp (Finset.mem_filter.mp hab).1).1⟩
  · intro K _ _ m G w T hM ht
    exact ⟨(PinHeight.primary hM ht v_H hne).1,
      fun x => PinExtreme.primary_iff hM ht v_H hne x⟩

/-- Conjugate `OL`-polynomial coordinate maps `(f, h)` on left by `c₂ ∈ GL_m(OL)` and on
right by `b₁ ∈ GL_n(OL)`. -/
def matConjPoly {R : Type} [CommRing R] {m : ℕ} (g : (Matrix (Fin m) (Fin m) R)ˣ) :
    Bool × Fin m × Fin m → MvPolynomial (Bool × Fin m × Fin m) R := fun ⟨bl, i, j⟩ =>
  if bl then ∑ u : Fin m, ∑ v : Fin m, C (g.val i u * g.inv v j) * X (true, u, v)
  else ∑ u : Fin m, ∑ v : Fin m, C (g.val i u * g.inv v j) * X (false, u, v)

lemma eval₂_matConjPoly {R S : Type} [CommRing R] [Field S] {m : ℕ}
    (φ : R →+* S) (g : (Matrix (Fin m) (Fin m) R)ˣ) (x : (Matrix (Fin m) (Fin m) S)ˣ)
    (k : Bool × Fin m × Fin m) :
    eval₂ φ (matPt x) (matConjPoly g k) =
      matPt (Units.map (φ.mapMatrix.toMonoidHom) g * x * (Units.map (φ.mapMatrix.toMonoidHom) g)⁻¹) k := by
  rcases k with ⟨bl, i, j⟩
  cases bl
  · simp only [matConjPoly, Bool.false_eq_true, ite_false, eval₂_sum, eval₂_mul, eval₂_C, eval₂_X, matPt]
    have hinv : (Units.map (φ.mapMatrix.toMonoidHom) g * x * (Units.map (φ.mapMatrix.toMonoidHom) g)⁻¹).inv =
        g.val.map φ * x.inv * g.inv.map φ :=
      congrArg Units.val (show (Units.map (φ.mapMatrix.toMonoidHom) g * x * (Units.map (φ.mapMatrix.toMonoidHom) g)⁻¹)⁻¹ =
        Units.map (φ.mapMatrix.toMonoidHom) g * x⁻¹ * (Units.map (φ.mapMatrix.toMonoidHom) g)⁻¹ by
        simp [mul_inv_rev, mul_assoc])
    rw [hinv]
    simp only [Matrix.mul_apply, Finset.sum_mul, Matrix.map_apply]
    conv_rhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by rw [map_mul]; ring
  · simp only [matConjPoly, ite_true, eval₂_sum, eval₂_mul, eval₂_C, eval₂_X, matPt]
    change _ = (g.val.map φ * x.val * g.inv.map φ) i j
    simp only [Matrix.mul_apply, Finset.sum_mul, Matrix.map_apply]
    conv_rhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by rw [map_mul]; ring

/-- Convert a `RootMap` whose unit polynomial lives over `kd` (via `ι : kd →+* K`) into its
`Polynomial kd` matrix unit, checking `0` and `-x` identities. -/
lemma evalPolyUnit_zero_neg {kd K : Type} [CommRing kd] [Field K] {m : ℕ}
    (ι : kd →+* K) (u : (Matrix (Fin m) (Fin m) (Polynomial kd))ˣ)
    (h0 : evalPolyUnit ι u 0 = 1)
    (hadd : ∀ x y : K, evalPolyUnit ι u (x + y) = evalPolyUnit ι u x * evalPolyUnit ι u y) :
    ∀ x : K, (evalPolyUnit ι u x)⁻¹ = evalPolyUnit ι u (-x) := fun x =>
  (eq_inv_of_mul_eq_one_right (by rw [← hadd, add_neg_cancel, h0])).symm

end
end V4UMPA
