import Conjectures.Bsd.ClosureEcExistence.EcMetric
import Conjectures.Bsd.ClosureExportTowerBridge.GeoA
import Conjectures.Bsd.ClosureSeedPlace

/- Uses elliptic doubling identities from the verified LfunctionRational Part61,
   in the allowed EcMetric dependency closure: @finn-fengming,
   commit c653ab980e71f79ef42b93488d9e8bae1dca9a9e, CI job_9795c8661776fcdedac503da.
   https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/c653ab980e71f79ef42b93488d9e8bae1dca9a9e -/
noncomputable section
open OAI.NumberTheory.RankCircuits
open Conjectures.Bsd
open Conjectures.Bsd.SeedEcTower.Curve

private theorem deltaDouble (G : EC.Geo) (w : EC.World) (Q : EC.Pt) :
    G.delta w (2 • Q : EC.Pt) = w.v (2 * G.T.y Q) * G.delta w Q ^ 4 := by
  obtain ⟨z,rfl⟩ := EC.pr_surjective Q
  have eq : w.v (G.T.sigma (z+z)) =
      w.v (2 * G.T.y (EC.pr z)) * w.v (G.T.sigma z)^4 := by
    rw [G.T.sigma_double,
      show (-2:ℂ) * G.T.y (EC.pr z) = -(2 * G.T.y (EC.pr z)) by ring,
      map_mul, map_pow, w.v.map_neg]
  rw [G.metric, map_add, G.metric] at eq
  have hlog : G.logN w (EC.pr z+EC.pr z) = (4:ℝ)*G.logN w (EC.pr z) := by
    simpa [two_nsmul, show (2:ℝ)^2 = 4 by norm_num] using G.logN_nsmul w 2 (EC.pr z)
  rw [hlog, show (4:ℝ) = (4:ℕ) by norm_num,Real.exp_nat_mul,mul_pow] at eq
  rw [two_nsmul]
  apply mul_right_cancel₀ (pow_ne_zero 4 (Real.exp_ne_zero (G.logN w (EC.pr z))))
  calc
    _ = _ := eq
    _ = _ := by ring

private theorem deltaTwoTorsion (G : EC.Geo) (w : EC.World) {Q : EC.Pt}
    (hq : Q ≠ 0) (h2 : (2:ℕ) • Q = 0) :
    w.v (3 * G.T.x Q ^ 2 + (G.a:ℂ)) * G.delta w Q^4 = 1 := by
  obtain ⟨z,rfl⟩ := EC.pr_surjective Q
  have ha : EC.pr z + EC.pr z = 0 := by simpa only [two_nsmul] using h2
  have hL := G.logN_nsmul w 2 (EC.pr z)
  rw [h2,G.logN_zero] at hL
  have hz : G.logN w (EC.pr z) = 0 := by norm_num at hL; linarith
  have eq := congrArg w.v (G.T.eps_double hq ha)
  rw [w.v_eps (by rw [map_add,ha]),map_mul,w.v.map_neg,map_pow,G.metric,hz,
    Real.exp_zero,mul_one,G.toModel.fits.A] at eq
  exact eq.symm

private theorem realLogOfGreen {d m : ℝ} (hd : 0 < d) (hm : 0 < m)
    (he : d^2*m = 1) : Real.log m / 2 = -Real.log d := by
  have eq := congrArg Real.log he
  rw [Real.log_mul (pow_ne_zero _ hd.ne') hm.ne',Real.log_pow,Real.log_one] at eq
  norm_num at eq
  linarith

theorem Conjectures.Bsd.ClosureC15SeedGreenCoordinateTransfer : ∀ (E : Conjectures.Bsd.SeedEcTower.Curve) (K : Type) [Field K] [CharZero K] (i : K →+* ℂ) (v : Conjectures.Bsd.SeedPlace.Place K) (G : OAI.NumberTheory.RankCircuits.EC.Geo) (e : Conjectures.Bsd.SeedEcTower.Curve.Point E ℂ ≃+ OAI.NumberTheory.RankCircuits.EC.Pt) (w : OAI.NumberTheory.RankCircuits.EC.World) (g : OAI.NumberTheory.RankCircuits.EC.Pt → ℝ),
G.a = E.a → G.b = E.b →
(∀ P : Conjectures.Bsd.SeedEcTower.Curve.Point E ℂ, G.T.x (e P) = Conjectures.Bsd.SeedEcTower.Curve.Point.x (E := E) P ∧ G.T.y (e P) = Conjectures.Bsd.SeedEcTower.Curve.Point.y (E := E) P) →
(∀ t : K, w.v (i t) = v.abs t) →
g 0 = 1 → (∀ Q : OAI.NumberTheory.RankCircuits.EC.Pt, Q ≠ 0 → g Q = G.delta w Q) →
let x : Conjectures.Bsd.SeedEcTower.Curve.Point E K → K := Conjectures.Bsd.SeedEcTower.Curve.Point.x (E := E);
let y : Conjectures.Bsd.SeedEcTower.Curve.Point E K → K := Conjectures.Bsd.SeedEcTower.Curve.Point.y (E := E);
let X : Conjectures.Bsd.SeedEcTower.Curve.Point E K → K := fun P => (Conjectures.Bsd.SeedEcTower.Curve.Point.toProj (E := E) P).x;
let Y : Conjectures.Bsd.SeedEcTower.Curve.Point E K → K := fun P => (Conjectures.Bsd.SeedEcTower.Curve.Point.toProj (E := E) P).y;
let Z : Conjectures.Bsd.SeedEcTower.Curve.Point E K → K := fun P => (Conjectures.Bsd.SeedEcTower.Curve.Point.toProj (E := E) P).z;
let deltaV : Conjectures.Bsd.SeedEcTower.Curve.Point E K → ℝ := fun P => G.delta w (e (Conjectures.Bsd.SeedEcTower.Curve.map E i P));
let greenV : Conjectures.Bsd.SeedEcTower.Curve.Point E K → ℝ := fun P => g (e (Conjectures.Bsd.SeedEcTower.Curve.map E i P));
let slack : ℝ := OAI.NumberTheory.RankCircuits.EC.Geo.slack G w;
(1 ≤ slack ∧ v.abs (E.a : K) ≤ slack ∧ v.abs (E.b : K) ≤ slack) ∧
(greenV 0 = 1 ∧ ∀ P : Conjectures.Bsd.SeedEcTower.Curve.Point E K, (deltaV P = 0 ↔ P = 0) ∧ 0 < greenV P ∧ greenV P ≤ slack ∧ greenV (-P) = greenV P ∧ deltaV (-P) = deltaV P ∧ deltaV P = greenV P * v.abs (Z P)) ∧
(∀ P : Conjectures.Bsd.SeedEcTower.Curve.Point E K, let u : ℝ := greenV P ^ 2 * max (v.abs (X P)) (v.abs (Z P) ^ 2);
  max (v.abs (X P)) (v.abs (Z P) ^ 2) = max 1 (v.abs (x P)) ∧ u ≤ slack ∧ 1 ≤ slack * u ∧ greenV P ^ 3 * v.abs (Y P) ≤ slack ^ 5) ∧
(∀ (p : Nat.Primes) (j : ℂ ≃+* OAI.NumberTheory.RankCircuits.Cp p), w = OAI.NumberTheory.RankCircuits.EC.World.fin (p := p) j → ∀ P : Conjectures.Bsd.SeedEcTower.Curve.Point E K, G.toModel.Good p ∨ 1 < v.abs (x P) → greenV P ^ 2 * max (v.abs (X P)) (v.abs (Z P) ^ 2) = 1 ∧ Real.log (max 1 (v.abs (x P))) / 2 = -Real.log (greenV P)) ∧
((∀ P : Conjectures.Bsd.SeedEcTower.Curve.Point E K, deltaV ((2 : ℕ) • P) = v.abs (2 * y P) * deltaV P ^ 4) ∧ (∀ P : Conjectures.Bsd.SeedEcTower.Curve.Point E K, P ≠ 0 → (2 : ℕ) • P = 0 → v.abs (3 * x P ^ 2 + (E.a : K)) * deltaV P ^ 4 = 1) ∧ (∀ P Q : Conjectures.Bsd.SeedEcTower.Curve.Point E K, greenV P ^ 2 * greenV Q ^ 2 * v.abs (X P * Z Q ^ 2 - X Q * Z P ^ 2) = deltaV (P + Q) * deltaV (P - Q))) ∧
(∀ (P : Conjectures.Bsd.SeedEcTower.Curve.Point E K) (h : K), h * X ((2 : ℕ) • P) = ((X P)^2 - (E.a : K) * (Z P ^ 2)^2)^2 - 8 * (E.b : K) * X P * (Z P ^ 2)^3 → h * Z ((2 : ℕ) • P)^2 = 4 * Z P ^ 2 * ((X P)^3 + (E.a : K) * X P * (Z P ^ 2)^2 + (E.b : K) * (Z P ^ 2)^3) → greenV ((2 : ℕ) • P)^2 = v.abs h * greenV P ^ 8) := by
  classical
  intro E K _ _ i v G e w g ha hb hxy hv hg0 hg
  intro x y X Y Z deltaV greenV slack
  let f : E.Point K →+ EC.Pt := e.toAddMonoidHom.comp (E.map i)
  have hf : Function.Injective f := e.injective.comp (E.map_injective i)
  have fz (P) : f P = 0 ↔ P = 0 := map_eq_zero_iff f hf
  have fn (P) (hp : P ≠ 0) : f P ≠ 0 := (fz P).not.mpr hp
  have hxC (P) : G.T.x (f P) = i (x P) :=
    (hxy (E.map i P)).1.trans (Point.x_map i P)
  have hyC (P) : G.T.y (f P) = i (y P) :=
    (hxy (E.map i P)).2.trans (Point.y_map i P)
  have hxv (P) : w.v (G.T.x (f P)) = v.abs (x P) := by rw [hxC,hv]
  have hyv (P) : w.v (G.T.y (f P)) = v.abs (y P) := by rw [hyC,hv]
  have hδ0 : deltaV 0 = 0 := by change G.delta w (f 0) = 0; simp
  have hg0' : greenV 0 = 1 := by change g (f 0) = 1; rw [map_zero,hg0]
  have hd_eq (P) : deltaV P = 0 ↔ P = 0 :=
    (G.delta_eq_zero w (f P)).trans (fz P)
  have hd_pos (P) (hp : P ≠ 0) : 0 < deltaV P := G.delta_pos w (fn P hp)
  have green_eq (P : E.Point K) (hp : P ≠ 0) : greenV P = deltaV P := hg _ (fn P hp)
  have hdneg (P) : deltaV (-P) = deltaV P := by
    change G.delta w (f (-P)) = G.delta w (f P)
    simp
  have hgpos (P) : 0 < greenV P := by
    by_cases hp : P = 0
    · rw [hp,hg0']; norm_num
    · rw [green_eq P hp]; exact hd_pos P hp
  have hs : 1 ≤ slack := G.one_le_slack w
  have hs0 : 0 ≤ slack := zero_le_one.trans hs
  have hgle (P) : greenV P ≤ slack := by
    by_cases hp : P = 0
    · rw [hp,hg0']; exact hs
    · rw [green_eq P hp]; exact G.delta_le w (f P)
  have hgn (P) : greenV (-P) = greenV P := by
    by_cases hp : P = 0
    · simp [hp]
    · rw [green_eq (-P) (neg_ne_zero.mpr hp), green_eq P hp, hdneg]
  have X0 : X 0 = 1 := rfl
  have Y0 : Y 0 = 1 := rfl
  have Z0 : Z 0 = 0 := rfl
  have x0 : x 0 = 0 := rfl
  have y0 : y 0 = 0 := rfl
  have Xn (P) (hp : P ≠ 0) : X P = x P := by
    cases P with
    | zero => exact (hp rfl).elim
    | some => rfl
  have Yn (P) (hp : P ≠ 0) : Y P = y P := by
    cases P with
    | zero => exact (hp rfl).elim
    | some => rfl
  have Zn (P) (hp : P ≠ 0) : Z P = 1 := by
    cases P with
    | zero => exact (hp rfl).elim
    | some => rfl
  have coord (P) : max (v.abs (X P)) (v.abs (Z P)^2) = max 1 (v.abs (x P)) := by
    by_cases hp : P = 0
    · rw [hp,X0,Z0,x0,map_one,map_zero]
      norm_num
    · rw [Xn P hp,Zn P hp,map_one,one_pow,max_comm]
  have hdgreen (P) : deltaV P = greenV P * v.abs (Z P) := by
    by_cases hp : P = 0
    · rw [hp,hδ0,Z0,map_zero,mul_zero]
    · rw [Zn P hp,map_one,mul_one,green_eq P hp]
  have hdouble (P) : deltaV ((2:ℕ) • P) = v.abs (2*y P) * deltaV P^4 := by
    have eq := deltaDouble G w (f P)
    change G.delta w (f (2 • P)) = v.abs (2*y P) * G.delta w (f P)^4
    rw [map_nsmul]
    rw [eq,hyC,←map_ofNat i 2,←map_mul,hv]
  have htors (P) (hp : P ≠ 0) (h2 : (2:ℕ) • P = 0) :
      v.abs (3*x P^2+(E.a:K))*deltaV P^4 = 1 := by
    have hz : (2:ℕ) • f P = 0 := by rw [←map_nsmul, h2,map_zero]
    have he := deltaTwoTorsion G w (fn P hp) hz
    rw [hxC,ha,←map_intCast i,←map_ofNat i 3,←map_pow,←map_mul,←map_add,hv] at he
    exact he
  refine ⟨?_,⟨hg0',fun P => ⟨hd_eq P,hgpos P,hgle P,hgn P,hdneg P,hdgreen P⟩⟩,
    ?_,?_,⟨hdouble,htors,?_⟩,?_⟩
  · have h := G.v_coeff w
    rw [ha,hb,←map_intCast i,←map_intCast i,hv,hv] at h
    exact ⟨hs,h⟩
  · intro P
    dsimp only
    refine ⟨coord P,?_⟩
    rw [coord]
    by_cases hp : P = 0
    · rw [hp,hg0',x0,Y0,map_zero,map_one]
      norm_num
      exact ⟨hs,one_le_pow₀ hs⟩
    · rw [Yn P hp, green_eq P hp]
      have h := G.delta_x w (fn P hp)
      have hy := (G.delta_xy w (f P)).2
      dsimp only at h
      rw [hxv] at h
      rw [hyv] at hy
      exact ⟨h.1,h.2,hy⟩
  · intro p j hw P h
    subst w
    have he : greenV P^2 * max 1 (v.abs (x P)) = 1 := by
      by_cases hp : P = 0
      · rw [hp,hg0',x0,map_zero]; norm_num
      · rw [green_eq P hp]
        have h' : G.toModel.Good p ∨ 1 < (EC.World.fin j).v (G.T.x (f P)) := by
          rw [hxv]; exact h
        have h'' := G.x_exact j (f P) (fn P hp) (by
          rw [←EC.World.v_fin]; exact h')
        rw [←EC.World.v_fin,hxv] at h''
        exact h''
    rw [coord]
    exact ⟨he,realLogOfGreen (hgpos P) (zero_lt_one.trans_le (le_max_left ..)) he⟩
  · intro P Q
    by_cases hp : P = 0
    · subst P
      rw [X0,Z0,hg0',zero_add,zero_sub,hdneg]
      simp only [one_pow,zero_pow (by decide : 2 ≠ 0),mul_zero,sub_zero,one_mul,map_pow]
      rw [hdgreen Q]
      ring
    · by_cases hq : Q = 0
      · subst Q
        rw [X0,Z0,hg0',add_zero,sub_zero]
        simp only [one_pow,zero_pow (by decide : 2 ≠ 0),mul_zero,one_mul,zero_sub,mul_one]
        rw [hdgreen P,v.abs.map_neg,map_pow]
        ring
      · rw [Xn P hp,Xn Q hq,Zn P hp,Zn Q hq,one_pow,mul_one,mul_one,green_eq P hp,green_eq Q hq]
        have h := G.chordal w (fn P hp) (fn Q hq)
        rw [hxC,hxC,←map_sub,hv,←map_add f,←map_sub f] at h
        exact h
  · intro P h hx hz
    by_cases hp : P = 0
    · subst P
      have hh : h = 1 := by
        simpa only [nsmul_zero,X0,Z0,zero_pow (by decide : 2 ≠ 0),
          zero_pow (by decide : 3 ≠ 0),one_pow,mul_zero,sub_zero,mul_one] using hx
      rw [nsmul_zero,hg0',hh,map_one]; norm_num
    · by_cases h2 : (2:ℕ) • P = 0
      · rw [h2,X0,Xn P hp,Zn P hp] at hx
        simp only [one_pow,mul_one] at hx
        have hy : y P = 0 := by
          have z := hdouble P
          rw [h2,hδ0] at z
          have hvz := (mul_eq_zero.mp z.symm).resolve_right (pow_ne_zero _ (hd_pos P hp).ne')
          exact (mul_eq_zero.mp (v.abs.eq_zero.mp hvz)).resolve_left (by norm_num)
        have he := Point.on hp
        change y P^2 = x P^3 + (E.a:K)*x P + (E.b:K) at he
        have hh : h = (3*x P^2+(E.a:K))^2 := calc
          _ = _ := hx
          _ = (3*x P^2+(E.a:K))^2 - 8*x P*(x P^3+(E.a:K)*x P+(E.b:K)) := by ring
          _ = _ := by rw [←he,hy]; ring
        have ht := htors P hp h2
        rw [h2,hg0',green_eq P hp,hh,map_pow]
        calc
          (1:ℝ)^2 = (v.abs (3*x P^2+(E.a:K))*deltaV P^4)^2 := by rw [ht]
          _ = _ := by ring
      · rw [Zn ((2:ℕ) • P) h2,Xn P hp,Zn P hp] at hz
        simp only [one_pow,mul_one] at hz
        have he := Point.on hp
        change y P^2 = x P^3 + (E.a:K)*x P + (E.b:K) at he
        have hh : h = (2*y P)^2 := by rw [hz,←he]; ring
        rw [green_eq ((2:ℕ) • P) h2,green_eq P hp,hdouble P,hh,map_pow]
        ring
