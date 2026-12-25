import Mathlib
import Conjectures.CenterManuscripts.SurfaceFilterBarrier.Lower
import Conjectures.CenterManuscripts.SurfaceFilterBarrier.Exceptions

namespace SFB
noncomputable section

open SurfaceCore SurfaceDigitLength SurfaceGrowthGap Polynomial
structure Setup (W : ℕ → Prop) where
  D : Data
  X : Aux D
  good : D.Good W
  t0 : ℕ
  t2 : 2 ≤ t0
  big : ∀ T : ℤ, (t0:ℤ) ≤ T → Big D X T
  seed : ∀ T : ℤ, (t0:ℤ) ≤ T → ∀ j, seedAt D T j < KS D T
  c : ℕ
  r : ℕ
  lift : ∀ (e : ℕ) (w : Word) (T : ℤ), (c:ℤ)*(1+e+(w.length:ℤ))^r < T →
    (∃ x y z : ℤ, D.fwdAt T e x y z = at3 T (D.orb w)) → D.Exact e w
  d : ℕ
  s : ℕ
  shrink : Short D d s

variable {W : ℕ → Prop}
-- The size choices are adapted from SurfaceGrowthGap.Assembly.
lemma setup (hW : REPred W) : Nonempty (Setup W) := by
  obtain ⟨G,hG⟩ := exists_cfg W hW
  let D := G.data
  have hD : D.Good W := Cfg.good hG
  obtain ⟨X⟩ := aux_exists D hD
  have hE : Extra D := ⟨hD.cX_lc,hD.cY_lc,hD.wz_lc,hD.wz_lt⟩
  obtain ⟨T1,hT1⟩ := ev_big hD hE X
  obtain ⟨T2,hT2⟩ : Ev (fun T => Sg D T < KS D T) := by
    obtain ⟨_,g1,g2,g3,g4⟩ := degs hD
    exact ev_lt (lo_KS hD) (ob_Sg hD) (by omega)
  obtain ⟨c,r,hlift⟩ := hD.lift
  obtain ⟨d,s,hs⟩ := short_exists (Cfg.liftHyp hG)
  let T0 := (max (max T1 T2) 2).toNat
  refine ⟨⟨D,X,hD,T0,by unfold T0;omega,fun T h => hT1 T (by unfold T0 at h;omega),?_,c,r,hlift,d,s,hs⟩⟩
  intro T hT j
  have hsg := hT2 T (by unfold T0 at hT;omega)
  rw [seedAt_val]
  have h1 := hD.α_pos T; have h2 := hD.β_pos T; have h3 := hD.γ_pos T; have h4 := hD.S_pos T
  simp only [Sg,eval_add] at hsg
  fin_cases j <;> simp [eval_add] <;> linarith

namespace Setup
variable (S : Setup W)
def C := S.c * (1+S.X.C3)^S.r + S.t0
def A := S.r+1
def T (b e : ℕ) (t : ℤ) := Tv S.C S.A e b t
def G := MvPolynomial.map (phi S.C S.A) (pdOf S.X).P
def solves (b e : ℕ) (t : ℤ) (p : Pt) :=
  evP (pdOf S.X).P (S.T b e t) e (p 0) (p 1) (p 2) = 0
def ok (b e : ℕ) (L : Tests) (t : ℤ) (p : Pt) := S.solves b e t p ∧ test L (extend t p)

lemma leC : S.t0 ≤ S.C := by unfold C;omega
lemma leT (b e : ℕ) (t : ℤ) : (S.t0:ℤ) ≤ S.T b e t := by
  unfold T;have := S.leC;have := Tv_ge S.C S.A e b t;omega
lemma size (b e : ℕ) (t : ℤ) : Big S.D S.X (S.T b e t) := S.big _ (S.leT b e t)
lemma env_good (b e : ℕ) (t : ℤ) : (env S.D (S.T b e t)).Good :=
  ⟨gh S.good _,fun j => by have h := S.seed _ (S.leT b e t) j;rw [← Ks_eq] at h;exact h⟩

-- Degree and the monotone family are adapted from SurfaceDigitLength.sec3_ext.
lemma degree : S.G.totalDegree = 3 := by
  let D := S.D
  let X := S.X
  have hD : D.Good W := S.good
  have hWz0 : X.Wz.eval 0 ≠ 0 := by
    intro h
    have := X.eval_W X.Wz D.wz X.hz 0
    rw [h] at this
    push_cast at this
    have hw := hD.wz_ne 0
    push_cast at hw
    have hM : (X.M : ℚ) ≠ 0 := by exact_mod_cast X.Mpos.ne'
    exact hw ((mul_eq_zero.mp this.symm).resolve_left hM)
  set N0 : ℤ := if X.Wx.eval 0 + X.Wy.eval 0 = 0 then 1 else 0 with hN0
  have hN : X.Wx.eval 0 + X.Wy.eval 0 + N0 * X.Wz.eval 0 ≠ 0 := by
    rw [hN0]; split_ifs with h
    · rw [h, one_mul, zero_add]; exact hWz0
    · rw [zero_mul, add_zero]; exact h
  have hK0 : D.K.eval 0 ≠ 0 := by
    have h1 := hD.growth 0
    have := hD.α_pos 0; have := hD.β_pos 0; have := hD.γ_pos 0; have := hD.S_pos 0
    have := abs_nonneg (D.a.eval 0); have := abs_nonneg (D.b.eval 0)
    have := abs_nonneg (D.c.eval 0)
    intro h; rw [h] at h1; linarith
  have htd : (pdOf X).P.totalDegree = 3 :=
    (pdOf X).totalDegree_P N0 (by show ((X.M : ℤ)) ≠ 0; exact_mod_cast X.Mpos.ne') hK0 (hD.cX_ne 0) (hD.cY_ne 0) hN
  rw [G,totalDegree_map_phi]; exact htd

lemma positive {b e : ℕ} (hb : 2 ≤ b) (he : W e) :
    ∃ p : Pt, S.solves b e (dig b (p 2)) p := by
  let D := S.D
  let X := S.X
  have hD : D.Good W := S.good
  have hBig := S.big
  have hcomp : ∀ Mt : ℕ, ∃ (x y z : ℤ → ℤ) (c k : ℕ), ∀ T : ℤ, (S.t0:ℤ) ≤ T →
      evP (pdOf X).P T e (x T) (y T) (z T) = 0 ∧ T ^ Mt ≤ z T ∧ z T ≤ z (T + 1) ∧
        z T ≤ (c : ℤ) * T ^ k := by
    intro Mt
    obtain ⟨w, hred, hlen, x, y, z, hex⟩ := hD.long_words e he (Mt + X.C3)
    obtain ⟨i0, i1, i2⟩ := exact_ids X e w x y z hex
    set Zpoly : ℤ[X] := z + Polynomial.X ^ X.d * (1 + (e : ℤ[X]) + x + y) with hZp
    refine ⟨fun T => x.eval T, fun T => y.eval T,
      fun T => z.eval T + T ^ X.d * (1 + e + x.eval T + y.eval T),
      (cB Zpoly).toNat, Zpoly.natDegree, ?_⟩
    intro T hT
    have B := hBig T hT
    have B1 := hBig (T + 1) (by omega)
    have hT2 := B.T2
    -- identities at an integer
    have ids : ∀ t : ℤ, D.α.eval t + D.cX.eval t * x.eval t = orbAt D w t 0 ∧
        D.β.eval t + D.cY.eval t * y.eval t = orbAt D w t 1 ∧
        wnum X t e (x.eval t) (y.eval t) (z.eval t + t ^ X.d * (1 + e + x.eval t + y.eval t))
          = (X.M : ℤ) * orbAt D w t 2 := by
      intro t
      refine ⟨?_, ?_, ?_⟩
      · have := congrArg (Polynomial.eval t) i0
        rw [eval_add, eval_mul, SurfaceDigitLength.orb_eval] at this; exact this
      · have := congrArg (Polynomial.eval t) i1
        rw [eval_add, eval_mul, SurfaceDigitLength.orb_eval] at this; exact this
      · have := congrArg (Polynomial.eval t) i2
        simp only [eval_add, eval_mul, eval_natCast] at this
        rw [SurfaceDigitLength.orb_eval] at this
        simp only [wnum]
        unfold orbAt
        rw [← this]; ring
    obtain ⟨hu, hv, hw⟩ := ids T
    obtain ⟨hu1, hv1, hw1⟩ := ids (T + 1)
    obtain ⟨-, -, hz1, -, -, hgrow⟩ := core_at hD X B e w hred _ _ _ hu hv hw
    refine ⟨?_, ?_, ?_, ?_⟩
    · -- the equation
      rw [evP_pd, hu, hv, hw, Gp_cub, ← p_eq, orbAt, SurfaceDigitLength.cub_act, ← kappa_eval, sub_self, mul_zero]
    · -- growth
      have h1 : T ^ (Mt + X.C3) ≤ T ^ w.length := pow_le_pow_right₀ (by omega) hlen
      have h2 : T ^ (Mt + X.C3) = T ^ X.C3 * T ^ Mt := by rw [pow_add, mul_comm]
      have h3 : 0 < T ^ X.C3 := pow_pos (by omega) _
      have : T ^ X.C3 * T ^ Mt ≤ T ^ X.C3 * (z.eval T + T ^ X.d * (1 + e + x.eval T + y.eval T)) := by
        linarith
      exact le_of_mul_le_mul_left this h3
    · -- monotonicity
      exact mono_at hD X B B1 e w hred _ _ _ _ _ _ hu hv hw hu1 hv1 hw1
    · -- polynomial bound
      have hev : Zpoly.eval T = z.eval T + T ^ X.d * (1 + e + x.eval T + y.eval T) := by
        simp [hZp]
      have h1 := abs_eval_le Zpoly T (by omega)
      rw [hev] at h1
      have hc : ((cB Zpoly).toNat : ℤ) = cB Zpoly := Int.toNat_of_nonneg (cB_nonneg _)
      rw [hc]
      exact (le_abs_self _).trans h1
  obtain ⟨x,y,z,-,h⟩ := complete_digit (r:=S.A) S.leC e b hb hcomp S.t2 0
  exact ⟨![x,y,z],h⟩
end Setup

end
end SFB
