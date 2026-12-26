import Conjectures.Bsd.ClosureStage2WindowFoundation.Ledgers
import Conjectures.Bsd.ClosureHwRailExistenceGaussian
import Conjectures.Bsd.ClosureHwEnvGoodTraceAngle

/- SPDX-License-Identifier: Apache-2.0
   Nonemptiness checks for the actual supply problem. Model construction adapted
   from Conjectures/Bsd/ClosureEcExistence/EcRankZero.lean at goldbach-proofs
   2d64e3328556d68d871e4b17370b919dae6abd12, openai/math
   25d68c071b4859f800ddbe07a3d51f37830104d2 EC/Existence.
   Specialize the integral curve to a = -4, b = 1, hence d = 1. We retain
   the positive index and the radical across the change of environment.
   The accuracy estimate is adapted from PC1-W29 Stage2Pictures.deliver. -/

noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC.Existence.WindowExample

private lemma deep {M : Model} {P : Pt} (ne : P ≠ 0) (hx : M.T.x P = (1:ℂ)/4) :
    ¬ IsOfFinAddOrder P := by
  intro ht
  let p : Nat.Primes := ⟨2, Nat.prime_two⟩
  obtain ⟨e⟩ := nonempty_ringEquiv_Cp p
  have hv : (World.fin e).v (M.T.x P) = (4:ℝ) := by
    rw [hx, show (4:ℂ) = (p.val:ℂ)^2 by norm_num [p],
      map_div₀,map_pow,map_one,World.v_p]
    norm_num [p]
  have hsq := M.rho_x (.fin e) ne
  rw [hv,max_eq_right (by norm_num : (1:ℝ) ≤ 4)] at hsq
  have hsq' : M.rho (.fin e) P ^ 2 = (1:ℝ)/4 := by linarith only [hsq]
  have h4 : M.rho (.fin e) P ^ 4 = (1:ℝ)/16 := by
    calc
      _ = (M.rho (.fin e) P ^ 2)^2 := by ring
      _ = _ := by rw [hsq']; norm_num
  have ht' := M.rho_tors e ne ht
  rw [h4] at ht'
  norm_num [p] at ht'

theorem model :
    ∃ e : Conjectures.Bsd.SeedEc.Env, e.a = -4 ∧ e.b = 1 ∧ e.r = 1 ∧ e.Untwisted := by
  have nd : 4 * (-4:ℤ)^3 + 27 * (1:ℤ)^2 ≠ 0 := by norm_num
  obtain ⟨T,h⟩ := exists_fits nd
  let M := h.model
  have hxy : On (-4) 1 ((1:ℂ)/4) ((1:ℂ)/8) := by norm_num [On]
  obtain ⟨P,ne,hx,hy⟩ := M.curve.exists_pt hxy
  rw [Model.curve_x] at hx
  rw [Model.curve_y] at hy
  have rp : M.Rational P := by
    intro g
    apply M.curve.ext (by simp)
    · rw [Model.curve_x,M.auto_x,hx,map_div₀,map_one,map_ofNat]
    · rw [Model.curve_y,M.auto_y,hy,map_div₀,map_one,map_ofNat]
  let s : Steps 1 →+ Pt :=
    { toFun := fun x => x 0 • P
      map_zero' := zero_smul _ _
      map_add' := fun _ _ => add_smul .. }
  have inj : Function.Injective s := by
    intro x y eq
    ext i
    rw [Subsingleton.elim i 0]
    exact (injective_zsmul_iff_not_isOfFinAddOrder.mpr (deep (M:=M) ne hx)) eq
  have rat x : M.Rational (s x) := by
    intro g
    change M.auto g (x 0 • P) = _
    rw [map_zsmul,rp g]
    rfl
  obtain ⟨E,ha,hb,hr,rad,gen,hgen,ho⟩ :=
    Model.env_tuned (E:=M) (r:=1) (rad:=1) (a:=s) (by decide) one_ne_zero inj rat
  obtain ⟨F,hfa,hfb,hfr,hfd,_⟩ :=
    Conjectures.Bsd.SeedEc.Transfer.exists_frozenEnv (E:=E) gen hgen ho
  exact ⟨F,hfa.trans ha,hfb.trans hb,hfr.trans hr,hfd.trans rad⟩

end OAI.NumberTheory.RankCircuits.EC.Existence.WindowExample

namespace Conjectures.Bsd.WindowU

open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.SeedTests.Window
open Conjectures.Bsd.W29
open Filter Real Classical

def support (e : SeedEc.Env) : Set Nat.Primes := (e.bad : Set Nat.Primes)ᶜ
def cut (e : SeedEc.Env) : ℝ := (e.r : ℝ) - 1/2

theorem example_env : ∃ e : SeedEc.Env, e.a = -4 ∧ e.b = 1 ∧ e.r = 1 ∧ e.Untwisted :=
  OAI.NumberTheory.RankCircuits.EC.Existence.WindowExample.model

theorem cofin (e : SeedEc.Env) : (support e)ᶜ.Finite := by simp [support]

theorem cut_pos (e : SeedEc.Env) : 0 < cut e := by
  have h : (1:ℝ) ≤ e.r := by exact_mod_cast e.r_pos
  unfold cut
  linarith

theorem rails (e : SeedEc.Env) : Nonempty (Tracks (support e) e.θ) :=
  ⟨⟨fun p _ => Classical.choice (ClosureHwRailExistenceGaussian (logp p) (e.θ p))⟩⟩

/-- Fix one gear before the return and lower its gain to the exact cutoff. -/
theorem tuned (e : SeedEc.Env) :
    ∃ G : Gear (e.r : ℝ), G.charge - 4*G.g = -2*cut e := by
  have hr : (0:ℝ) < e.r := Nat.cast_pos.mpr e.r_pos
  obtain ⟨G,h⟩ := Gear.choose hr (show cut e < e.r by unfold cut; linarith)
  let g := (G.charge + 2*cut e)/4
  have hg : 0 < g := by unfold g; linarith only [G.charge_nonneg hr, cut_pos e]
  have hlo : g ≤ G.g := by unfold g; linarith only [h]
  refine ⟨⟨G.m,G.hm,G.v,g,hg,?_⟩,?_⟩
  · filter_upwards [G.bracket] with k hk using
      (mul_le_mul_of_nonneg_right hlo (sq_nonneg k)).trans hk
  · change G.charge - 4 * g = _
    unfold g
    ring

def Valid (e : SeedEc.Env) (S : Scene) (d : Recipe) (U : ℝ) (v : Return) : Prop :=
  v.p ∈ support e ∧ 100*(U+1) < logp v.p ∧ v.Accurate d e.θ S.X U

structure Fits {I : Type} [Fintype I] {A : Set Nat.Primes}
    (P : Picture I A) (S : Scene) (d : Recipe) (U : ℝ) (v : Return) : Prop where
  scene : P.S = S
  book : P.d = d
  span : P.U = U
  echo : P.e = v
  norm : P.M = P.S.target P.d

/-- A negative echo cannot be accurate at the long scale, even without a rank flag. -/
theorem long_sign (S : Scene) (hx : 256 ≤ S.X) (v : Return) (r : Bool)
    {θ : Nat.Primes → ℝ} (ha : v.Accurate (recipe S r) θ S.X (S.X^27)) : v.ζ = 1 := by
  rcases v.sign with h | h
  · exact h
  have hm : jitter S.X ≤ v.error (recipe S r) θ := by
    rw [Return.error,h]
    change _ ≤ √(1 + -1 * cos (2*v.k*θ v.p)) + (1-(-1))/2 * jitter S.X
    linarith only [Real.sqrt_nonneg (1 + -1 * cos (2*v.k*θ v.p))]
  have hq : 256 * S.X ≤ S.X^27 :=
    (show 256*S.X ≤ S.X^2 by rw [sq]; exact mul_le_mul_of_nonneg_right hx (by linarith)).trans
      (pow_le_pow_right₀ S.big (by decide))
  have hhi : 2 * exp (110*S.X) < exp (S.X^27/2 + 12*S.X) := by
    have h₁ := add_one_le_exp (S.X^27/2 + 12*S.X - 110*S.X)
    have h₂ : 2 < exp (S.X^27/2 + 12*S.X - 110*S.X) := by linarith only [h₁,hq,hx]
    rwa [exp_sub,lt_div_iff₀ (exp_pos _)] at h₂
  have hlo := (le_div_iff₀ (exp_pos _)).mp (hm.trans ha.2)
  have hj := jitter_low S.big
  have hmul := mul_lt_mul_of_pos_left hhi (jitter_pos S.X)
  linarith only [hj,hmul,hlo]

theorem live_return (e : SeedEc.Env) (S : Scene) (r : Bool) (U ζ : ℝ)
    (hz : ζ = 1 ∨ (ζ = -1 ∧ U ≤ S.X)) :
    ∃ v : Return, Valid e S (recipe S r) U v ∧ v.ζ = ζ := by
  let H := U/2+12*S.X
  let T := max (100*(U+1)) H
  have hp : 0 < 1 / exp H := by positivity
  obtain ⟨p,hp₁,q,hq₁,m,n,hm,hn,hp₂,hq₂,_,hp₃,hq₃⟩ :=
    Echo.exists_pair (cofin e) (fun p h => ClosureHwEnvGoodTraceAngle e p h)
      T (pow_pos hp 2)
  have pick : ∃ p ∈ support e, ∃ k : ℕ, 0 < k ∧ T < logp p ∧
      |cos (2 * k * e.θ p) - -ζ| < (1 / exp H)^2 := by
    rcases hz with h|⟨h,_⟩
    · exact ⟨p,hp₁,m,hm,hp₂,by rw [h]; exact hp₃⟩
    · exact ⟨q,hq₁,n,hn,hq₂,by rw [h,neg_neg]; exact hq₃⟩
  obtain ⟨p,hs,k,hk,hT,hcos⟩ := pick
  let v : Return := ⟨p,k,ζ,hk,hz.imp_right And.left⟩
  obtain ⟨hl,hH⟩ := max_lt_iff.mp hT
  refine ⟨v,⟨hs,hl,?_,?_⟩,rfl⟩
  · have hgap : H ≤ v.gap := le_trans (show H ≤ 2*logp v.p by
      change H ≤ 2*logp p
      linarith only [hH,logp_pos p]) v.large
    rw [exp_neg]
    calc
      _ ≤ (exp H)⁻¹ := inv_anti₀ (exp_pos _) (exp_le_exp.mpr hgap)
      _ ≤ 2 / exp H := by rw [← one_div]; exact div_le_div_of_nonneg_right (by norm_num) (exp_pos _).le
  · change √(1+ζ*cos (2*k*e.θ p)) + (1-ζ)/2*jitter S.X ≤ 2 / exp H
    have hsq : √(1+ζ*cos (2*k*e.θ p)) ≤ 1 / exp H := by
      have hh := abs_lt.mp hcos
      have hle : 1+ζ*cos (2*k*e.θ p) ≤ (1 / exp H)^2 := by
        rcases hz.imp_right And.left with h|h <;> rw [h] at hh ⊢ <;> linarith [hh.1, hh.2]
      exact (Real.sqrt_le_sqrt hle).trans_eq (Real.sqrt_sq hp.le)
    have hj : (1-ζ)/2*jitter S.X ≤ 1 / exp H := by
      rcases hz with h|⟨h,hU⟩
      · rw [h]; linarith
      have hj' : jitter S.X ≤ 1 / exp H := (jitter_high _).trans
        (one_div_le_one_div_of_le (exp_pos _) (exp_le_exp.mpr (by unfold H; linarith [S.big])))
      rw [h]; linarith
    rw [show 2 / exp H = 1 / exp H + 1 / exp H by ring]
    exact add_le_add hsq hj

theorem scene_exists (X : ℝ) (hx : 1 ≤ X) :
    ∃ S : Scene, S.X = X ∧ ∃ h : 0 < S.X, S.P = Palette.hot h := by
  have h := zero_lt_one.trans_le hx
  exact ⟨⟨X,hx,Palette.hot h,le_rfl,by
    change ((1 : ℕ) : ℝ) ≤ exp (2*X)
    rw [Nat.cast_one]
    exact one_le_exp (by positivity)⟩, rfl, h, rfl⟩

theorem indices {I : Type} [Fintype I] {A : Set Nat.Primes} (P : Picture I A)
    (hm : P.M = P.S.target P.d) : Nonempty I ∧ Nonempty P.StripIdx := by
  obtain ⟨⟨i,u⟩⟩ := slots P hm
  exact ⟨⟨i⟩,⟨⟨i,u⟩⟩⟩

/-- Two cells an actual prime log apart. The plan has an edge, not just positive mass. -/
theorem active_pair (e : SeedEc.Env) (S : Scene) (r : Bool) (U : ℝ)
    (v : Return) (hv : Valid e S (recipe S r) U v)
    (hz : r = true → v.ζ = 1) (p : Nat.Primes)
    (hp : p ∈ support e) (hl : 100 < logp p) (hu : logp p ≤ U) :
    ∃ P : Picture Bool (support e), Fits P S (recipe S r) U v ∧
      Nonempty P.StripIdx ∧ Nonempty P.Edges := by
  let d := recipe S r
  let m := S.target d / 2
  have hm : 0 < m := by unfold m; linarith only [S.target_lb d]
  let c (i : Bool) : Cell := ⟨if i then logp p else 0, (0,0), m, hm, 1, Or.inl rfl⟩
  have H : 0 < logp p := logp_pos p
  have av (i j k : Bool) (h : i ≠ j) (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
      10 < |a*(c i).x + b*(c j).x - ((a:ℝ)+b)*(c k).x| := by
    have A : (1:ℝ) ≤ a := by exact_mod_cast ha
    have B : (1:ℝ) ≤ b := by exact_mod_cast hb
    have a1 := mul_le_mul_of_nonneg_right A H.le
    have b1 := mul_le_mul_of_nonneg_right B H.le
    cases i <;> cases j <;> cases k <;> try contradiction
    all_goals
      simp only [c, Bool.false_eq_true, ↓reduceIte]
      apply lt_abs.mpr
      first | left; linarith only [a1,b1,hl]
            | right; linarith only [a1,b1,hl]
  let P : Picture Bool (support e) := {
    S := S, t := 0, d := d, e := v, U := U, C := c
    jitter_ok := rfl
    inside := by
      intro i
      cases i
      · exact ⟨le_rfl,H.le.trans hu⟩
      · exact ⟨H.le,hu⟩
    apart := by intro i j h; cases i <;> cases j <;> simp [c,abs_of_pos H] at h ⊢ <;> exact hl
    avoid := fun i j k h a b ha hb _ => av i j k h a b ha hb
    rank := fun h => ⟨hz h, fun _ => rfl⟩
    span := hv.2.1
    prime := hv.1 }
  have hM : P.M = P.S.target P.d := by
    change (∑ _i : Bool, m) = S.target d
    rw [Fintype.sum_bool]
    unfold m
    ring
  have on : P.On false true false := ⟨by decide,fun _ => H⟩
  have edge : (p,false) ∈ P.arc false true false := by
    rw [Picture.arc, ite_eq_left on, mem_patch]
    refine ⟨hp,?_⟩
    change |logp p - 0 - shift (p,false)| ≤ 1
    norm_num [shift, ppow]
  obtain ⟨x,_⟩ := Tile.cover S.P (c false).a.1 (x := width) ⟨width_pos,le_rfl⟩
  obtain ⟨y,_⟩ := Tile.cover S.P (c true).a.1 (x := width) ⟨width_pos,le_rfl⟩
  exact ⟨P,⟨rfl,rfl,rfl,rfl,hM⟩, slots P hM, ⟨⟨false,true,false,⟨(p,false),edge⟩,x,y⟩⟩⟩

def LiveAt (e : SeedEc.Env) (S : Scene) (r : Bool) (U ζ : ℝ) : Prop :=
  ∃ v : Return, Valid e S (recipe S r) U v ∧ v.ζ = ζ ∧
    ∃ P : Picture Bool (support e), Fits P S (recipe S r) U v ∧
      Nonempty P.StripIdx ∧ Nonempty P.Edges

theorem live_scenes (e : SeedEc.Env) :
    ∀ᶠ X : ℝ in atTop, ∃ S : Scene, S.X = X ∧ (∃ h : 0 < S.X, S.P = Palette.hot h) ∧
      LiveAt e S false S.X 1 ∧ LiveAt e S false S.X (-1) ∧
      LiveAt e S false (S.X^27) 1 ∧ LiveAt e S true (S.X^27) 1 := by
  obtain ⟨p,hp,_,_,_,_,_,_,hl,_⟩ :=
    Echo.exists_pair (cofin e) (fun q h => ClosureHwEnvGoodTraceAngle e q h) 100 zero_lt_one
  filter_upwards [eventually_ge_atTop (logp p)] with X hx
  obtain ⟨S,hS,hot⟩ := scene_exists X (by linarith)
  subst X
  have h27 := hx.trans (le_self_pow₀ S.big (by decide : (27 : ℕ) ≠ 0))
  have live (r : Bool) (U ζ : ℝ) (hU : logp p ≤ U)
      (hz : ζ = 1 ∨ (ζ = -1 ∧ U ≤ S.X)) (hr : r = true → ζ = 1) : LiveAt e S r U ζ := by
    obtain ⟨v,hv,h⟩ := live_return e S r U ζ hz
    exact ⟨v,hv,h,active_pair e S r U v hv (fun a => h.trans (hr a)) p hp hl hU⟩
  exact ⟨S,rfl,hot,live false _ _ hx (.inl rfl) (by simp),
    live false _ _ hx (.inr ⟨rfl,le_rfl⟩) (by simp),
    live false _ _ h27 (.inl rfl) (by simp),live true _ _ h27 (.inl rfl) (fun _ => rfl)⟩

end Conjectures.Bsd.WindowU
