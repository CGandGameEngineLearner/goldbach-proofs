import Conjectures.Bsd.ClosureEcExistence.EcMetricExists
import Conjectures.Bsd.ClosureExportTowerBridge.GeoA
import Conjectures.Bsd.ClosureSeedPlace
import Conjectures.Bsd.ClosureC15GeoPlaceTransfer
import Conjectures.Bsd.ClosureC15SeedGreenCoordinateTransfer

/- Reuses these independently accepted community modules by @dts0:
   GeoPlaceTransfer, c0d5faca85d5cfb09b10fbbca0d1a7bbfa83a24b, CI job_5a9ca003902c11b29c927b4a.
   SeedGreenCoordinateTransfer, b815064b5d72f431d152783b344daea48a7b08c0, CI job_569f95542ee5044d357a7312.
   https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/c0d5faca85d5cfb09b10fbbca0d1a7bbfa83a24b
   https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/b815064b5d72f431d152783b344daea48a7b08c0 -/
noncomputable section
open OAI.NumberTheory.RankCircuits
open Conjectures.Bsd
open Conjectures.Bsd.SeedEcTower.Curve

theorem Conjectures.Bsd.ClosureC15NumericalGreenFamilyExistence : ∀ (E : Conjectures.Bsd.SeedEcTower.Curve) (K : Type) [Field K] [CharZero K] [Countable K] (i : K →+* ℂ),
∃ (C : ℝ) (g : Conjectures.Bsd.SeedPlace.Place K → Conjectures.Bsd.SeedEcTower.Curve.Point E K → ℝ),
let x : Conjectures.Bsd.SeedEcTower.Curve.Point E K → K := Conjectures.Bsd.SeedEcTower.Curve.Point.x (E := E);
let y : Conjectures.Bsd.SeedEcTower.Curve.Point E K → K := Conjectures.Bsd.SeedEcTower.Curve.Point.y (E := E);
let X : Conjectures.Bsd.SeedEcTower.Curve.Point E K → K := fun P => (Conjectures.Bsd.SeedEcTower.Curve.Point.toProj (E := E) P).x;
let Z : Conjectures.Bsd.SeedEcTower.Curve.Point E K → K := fun P => (Conjectures.Bsd.SeedEcTower.Curve.Point.toProj (E := E) P).z;
let D : ℤ := 4 * E.a ^ 3 + 27 * E.b ^ 2;
let u : Conjectures.Bsd.SeedPlace.Place K → Conjectures.Bsd.SeedEcTower.Curve.Point E K → ℝ := fun v P => g v P ^ 2 * max (v.abs (X P)) (v.abs (Z P ^ 2));
let d : Conjectures.Bsd.SeedPlace.Place K → Conjectures.Bsd.SeedEcTower.Curve.Point E K → ℝ := fun v P => g v P * v.abs (Z P);
(1 ≤ C ∧ ∀ v : Conjectures.Bsd.SeedPlace.Place K, g v 0 = 1 ∧ ∀ P : Conjectures.Bsd.SeedEcTower.Curve.Point E K, 0 < g v P ∧ g v P ≤ C ∧ g v (-P) = g v P) ∧
(∀ (v : Conjectures.Bsd.SeedPlace.Place K) (P : Conjectures.Bsd.SeedEcTower.Curve.Point E K), max (v.abs (X P)) (v.abs (Z P ^ 2)) = max 1 (v.abs (x P)) ∧ u v P ≤ C ∧ 1 ≤ C * u v P) ∧
(∀ (p : Nat.Primes) (j : Conjectures.Bsd.SeedPlace.FinEmb K p) (P : Conjectures.Bsd.SeedEcTower.Curve.Point E K), let v : Conjectures.Bsd.SeedPlace.Place K := Conjectures.Bsd.SeedPlace.Place.fin ⟨p,j⟩; ((5 ≤ p.val ∧ ¬ ((p.val : ℤ) ∣ D)) ∨ 1 < v.abs (x P)) → u v P = 1 ∧ Real.log (max 1 (v.abs (x P))) / 2 = -Real.log (g v P)) ∧
(∀ (v : Conjectures.Bsd.SeedPlace.Place K) (P : Conjectures.Bsd.SeedEcTower.Curve.Point E K), P ≠ 0 → ((2 : ℕ) • P ≠ 0 → g v ((2 : ℕ) • P) = v.abs (2 * y P) * g v P ^ 4) ∧ ((2 : ℕ) • P = 0 → v.abs (3 * x P ^ 2 + (E.a : K)) * g v P ^ 4 = 1)) ∧
(∀ (v : Conjectures.Bsd.SeedPlace.Place K) (P Q : Conjectures.Bsd.SeedEcTower.Curve.Point E K), g v P ^ 2 * g v Q ^ 2 * v.abs (X P * Z Q ^ 2 - X Q * Z P ^ 2) = d v (P + Q) * d v (P - Q)) := by
  classical
  intro E K _ _ _ i
  obtain ⟨⟨G,e,ha,hb,hxy,_,_⟩,_⟩ :=
    Conjectures.Bsd.ClosureC15GeoPlaceTransfer E K i (.arch i)
  have A (j : SeedPlace.Arch K) : ∃ h : ℂ ≃+* ℂ, ∀ t, h (i t) = j t :=
    EC.extend_pair i j
  have F (p : Nat.Primes) (j : SeedPlace.FinEmb K p) :
      ∃ h : ℂ ≃+* Cp p, ∀ t, h (i t) = j t := EC.extend_pair_Cp i j
  choose a hA using A
  choose b hF using F
  let W : SeedPlace.Place K → EC.World
    | .arch j => .inf (a j)
    | .fin ⟨p,j⟩ => .fin (b p j)
  have hW (v : SeedPlace.Place K) (t : K) : (W v).v (i t) = v.abs t := by
    cases v with
    | arch j =>
      change ‖a j (i t)‖ = ‖j t‖
      rw [hA]
    | fin v =>
      obtain ⟨p,j⟩ := v
      change ‖b p j (i t)‖ = ‖j t‖
      rw [hF]
  let C : ℝ := max 2 (G.Cgeo : ℝ)
  let f : E.Point K →+ EC.Pt := e.toAddMonoidHom.comp (E.map i)
  have hf : Function.Injective f := e.injective.comp (E.map_injective i)
  let gv (v : SeedPlace.Place K) (Q : EC.Pt) : ℝ :=
    if Q = 0 then 1 else G.delta (W v) Q
  let g (v : SeedPlace.Place K) (P : E.Point K) : ℝ := gv v (f P)
  have hgδ (v) (P) (hp : P ≠ 0) : g v P = G.delta (W v) (f P) := by
    have h : f P ≠ 0 := (map_eq_zero_iff f hf).not.mpr hp
    exact ite_eq_right h
  have H (v) := Conjectures.Bsd.ClosureC15SeedGreenCoordinateTransfer E K i v G e (W v) (gv v) ha hb hxy (hW v)
    (by simp [gv]) (by intro Q hQ; simp [gv,hQ])
  have hs (v) : G.slack (W v) ≤ C := G.slack_max (W v)
  have hC : 1 ≤ C := le_max_left _ _ |>.trans' (by norm_num)
  refine ⟨C,g,?_⟩
  intro x y X Z D u d
  have hd (v) (P) : G.delta (W v) (f P) = d v P := by
    obtain ⟨_,⟨_,h⟩,_,_,_,_⟩ := H v
    exact (h P).2.2.2.2.2
  refine ⟨⟨hC,?_⟩,?_,?_,?_,?_⟩
  · intro v
    obtain ⟨_,⟨h0,h⟩,_,_,_,_⟩ := H v
    refine ⟨h0,fun P => ?_⟩
    obtain ⟨_,hp,hle,hn,_,_⟩ := h P
    exact ⟨hp,hle.trans (hs v),hn⟩
  · intro v P
    obtain ⟨_,_,h,_,_,_⟩ := H v
    obtain ⟨he,hle,hlow,_⟩ := h P
    change max (v.abs (X P)) (v.abs (Z P^2)) = max 1 (v.abs (x P)) ∧
      g v P^2 * max (v.abs (X P)) (v.abs (Z P^2)) ≤ C ∧
      1 ≤ C * (g v P^2 * max (v.abs (X P)) (v.abs (Z P^2)))
    simp only [map_pow]
    refine ⟨he,hle.trans (hs v),hlow.trans (mul_le_mul_of_nonneg_right (hs v) ?_)⟩
    exact mul_nonneg (sq_nonneg _) (le_trans (v.abs.nonneg _) (le_max_left _ _))
  · intro p j P
    dsimp only
    intro h
    let v := SeedPlace.Place.fin ⟨p,j⟩
    obtain ⟨_,_,_,hx,_,_⟩ := H v
    have hgood : G.toModel.Good p ∨ 1 < v.abs (x P) := by
      simpa [EC.Model.Good,ha,hb,D,v] using h
    have e := hx p (b p j) rfl P hgood
    simp only [u,map_pow]
    exact e
  · intro v P hp
    obtain ⟨_,_,_,_,⟨hm,ht,_⟩,_⟩ := H v
    constructor
    · intro h2
      rw [hgδ v (2 • P) h2,hgδ v P hp]
      exact hm P
    · intro h2
      rw [hgδ v P hp]
      exact ht P hp h2
  · intro v P Q
    obtain ⟨_,_,_,_,⟨_,_,h⟩,_⟩ := H v
    rw [←hd v (P+Q),←hd v (P-Q)]
    exact h P Q
