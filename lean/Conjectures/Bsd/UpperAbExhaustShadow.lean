import Mathlib
import Conjectures.Bsd.ClosureUpperAirBudgetV1

noncomputable section

namespace Conjectures.Bsd.UpperAirBudgetV1.Chamber

open Filter Real
open scoped Topology Matrix
open OAI.NumberTheory.RankCircuits
open OAI.NumberTheory.RankCircuits.Assembly
open OAI.NumberTheory.RankCircuits.Assembly.Param

private abbrev Mat := GL (Fin 2) ℝ

private theorem sum_two {i j : Fin 2} (h : i ≠ j) (f : Fin 2 → ℝ) :
    ∑ k, f k = f i + f j := by
  rw [Fin.sum_univ_two]
  fin_cases i <;> fin_cases j
  · contradiction
  · rfl
  · exact add_comm ..
  · contradiction

private theorem dsq_flat_ch (r : ℝ) (g : Mat) (u v : Vec) :
    dsq r (flat g u) (flat g v) =
      (∑ i : Fin 2, (v.1 i - u.1 i) ^ 2) + r / 2 * (v.2 - u.2) ^ 2 := by
  rw [dsq, flat, flat, row_ofRow, row_ofRow, SPD.dsq_flat]
  rfl

private theorem chord_flat_ch (g : Mat) (u v : Vec) (t : ℝ) :
    (flat g u).chord (flat g v) t = flat g ((1 - t) • u + t • v) := by
  rw [chord, flat, flat, row_ofRow, row_ofRow, SPD.chord_flat]
  rfl

private theorem kill {g : Mat} {i j : Fin 2} (h : i ≠ j) (hj : g.val j 1 = 0) :
    ∃ a b θ, ∀ v : Fin 2 → ℝ,
      SPD.flat g v = SPD.hv (a + v j) (b + v i) θ := by
  let o := SPD.flat g 0
  refine ⟨o.logH, o.logV, o.theta, fun v => ?_⟩
  have entry (v : Fin 2 → ℝ) k :
      (SPD.flat g v).mat k 1 = g.val i k * exp (v i) * g.val i 1 := by
    rw [SPD.flat, SPD.mat_pull, SPD.mat_diagE, Matrix.mul_apply, sum_two h]
    simp [hj]
  have hv : (SPD.flat g v).logV = o.logV + v i := by
    apply exp_injective
    rw [exp_add, SPD.exp_logV, SPD.exp_logV, entry, entry]
    simp
    ring
  have hh : (SPD.flat g v).logH = o.logH + v j := by
    rw [SPD.logH, SPD.logH, hv, SPD.logdet_flat, SPD.logdet_flat, sum_two h]
    simp
    ring
  have ht : (SPD.flat g v).theta = o.theta := by
    rw [SPD.theta, SPD.theta, div_eq_div_iff (SPD.posDef _).diag_pos.ne'
      (SPD.posDef _).diag_pos.ne', entry, entry, entry, entry]
    field_simp
  rw [← hh, ← hv, ← ht, SPD.hv_coords]

private theorem exists_flat_generic_ch {p q : Param} (h : p.θ ≠ q.θ) :
    ∃ g : Mat, Generic g ∧ ∃ u v : Vec, p = flat g u ∧ q = flat g v := by
  obtain ⟨g, u, v, hu, hv⟩ := SPD.exists_flat p.row q.row
  have hp : p = ofRow (SPD.flat g u) p.c := by rw [← hu, ofRow_row]
  have hq : q = ofRow (SPD.flat g v) q.c := by rw [← hv, ofRow_row]
  refine ⟨g, ?_, (u, p.c), (v, q.c), hp, hq⟩
  intro j hj
  obtain ⟨i, hi⟩ := exists_ne j
  obtain ⟨a, b, θ, hv⟩ := kill hi hj
  apply h
  rw [hp, hq, hv, hv]
  simp [ofRow]

private theorem chart_ch {g : Mat} (hg : Generic g) {i j : Fin 2} (h : i ≠ j) :
    ∃ k a b θ, ∀ v : Vec, ((flat g v).shear k).row.pull SPD.swapXY =
      SPD.hv (a + v.1 j) (b + v.1 i) θ := by
  let k := -(g.val j 0) / g.val j 1
  let G := g * (SPD.shear k * SPD.swapXY)
  have hmul : (SPD.shear k * SPD.swapXY).val = !![0,1;1,k] := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [SPD.val_shear, SPD.swapXY, Matrix.mul_apply, Fin.sum_univ_two]
  have hG : G.val j 1 = 0 := by
    rw [show G.val = g.val * (SPD.shear k * SPD.swapXY).val from rfl, hmul,
      Matrix.mul_apply]
    simp only [Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    have hk : g.val j 0 + g.val j 1 * k = 0 := by
      dsimp [k]
      field_simp [hg j]
      ring
    simpa [mul_comm] using hk
  obtain ⟨a, b, θ, hv⟩ := kill h hG
  refine ⟨k, a, b, θ, fun v => ?_⟩
  rw [shear_row, SPD.pull_pull, flat, row_ofRow, SPD.pull_flat]
  exact hv _

private theorem chart_J_ch {r : ℝ} (hr : 0 < r) {g : Mat} (hg : Generic g) (i : Fin 2) :
    ∃ k c, ∀ v : Vec, log (J r ((flat g v).shear k)) = c + v.1 i + v.2 := by
  obtain ⟨j, hj⟩ := exists_ne i
  obtain ⟨k, a, b, θ, hv⟩ := chart_ch hg (Ne.symm hj)
  refine ⟨k, log r + b, fun v => ?_⟩
  have h : ((flat g v).shear k).row.mat 0 0 = exp (b + v.1 i) := by
    simpa [SPD.mat_swap, SPD.mat_hv] using
      congrArg (fun row => row.mat 1 1) (hv v)
  apply exp_injective
  rw [exp_log (J_pos hr _), J, h, show ((flat g v).shear k).c = v.2 from rfl]
  simp only [exp_add, exp_log hr]
  ring

private def Exact (r : ℝ) (D : Param → Param → ℝ) (g : Mat) (v : Vec) : Prop :=
  ∀ u, D (flat g u) (flat g (u + v)) ^ 2 = dsq r (flat g u) (flat g (u + v))

private theorem shadow_span {r : ℝ} {D : Param → Param → ℝ}
    (s : Shadow r D) {g : Mat} {v w : Vec}
    (hv : Exact r D g (v + v)) (hw : Exact r D g (w + w)) :
    Exact r D g (v + w) := by
  intro u
  let p := flat g u
  let q := flat g (u + (v + v))
  let a := flat g (u + v - w)
  let b := flat g (u + (v + w))
  have e : dsq r p q + dsq r a b =
      dsq r p a + dsq r p b + dsq r q a + dsq r q b := by
    simp [p, q, a, b, dsq_flat_ch, Fin.sum_univ_two]
    ring
  have h₁ : D p q ^ 2 = dsq r p q := hv u
  have h₂ : D a b ^ 2 = dsq r a b := by
    unfold b
    rw [show u + (v + w) = (u + v - w) + (w + w) by abel]
    exact hw _
  change D p b ^ 2 = _
  have hle1 := s.le p a
  have hle2 := s.le p b
  have hle3 := s.le q a
  have hle4 := s.le q b
  have hq := s.quad p q a b
  nlinarith [hle1, hle2, hle3, hle4, hq]

private theorem shadow_finish {r : ℝ} {D : Param → Param → ℝ}
    (s : Shadow r D)
    (he : ∀ g : Mat, Generic g → ∀ v : Vec, Exact r D g v)
    (p q : Param) : D p q ^ 2 = dsq r p q := by
  have h (p q : Param) (h : p.θ ≠ q.θ) : D p q ^ 2 = dsq r p q := by
    obtain ⟨g, hg, u, v, rfl, rfl⟩ := exists_flat_generic_ch h
    simpa [show u + (v - u) = v by abel] using he g hg (v - u) u
  by_cases hp : p.θ = q.θ
  swap; · exact h p q hp
  refine le_antisymm (s.le p q) ?_
  rw [← sq_ρ s.hr]
  suffices ρ r p q ≤ D p q by
    have hD0 := s.nonneg p q
    have hρ0 := ρ_nonneg r p q
    nlinarith
  apply le_of_forall_pos_le_add
  intro e he
  obtain ⟨k, hk, hke⟩ : ∃ k ≠ 0, 2 * exp (q.v - q.h) * k ^ 2 < e ^ 2 := by
    have hc : Continuous (fun k : ℝ => 2 * exp (q.v - q.h) * k ^ 2) := by fun_prop
    have hu : ∀ᶠ k in 𝓝[≠] (0 : ℝ), 2 * exp (q.v - q.h) * k ^ 2 < e ^ 2 :=
      hc.continuousWithinAt.eventually (gt_mem_nhds (by simp; positivity))
    exact (eventually_mem_nhdsWithin.and hu).exists
  have hl : (ρ r p q) ^ 2 ≤ D p (q.shear k) ^ 2 := by
    rw [h _ _ (by simpa [shear, hp] using hk), sq_ρ s.hr, dsq_theta _ _ _ hp, dsq]
    exact add_le_add_left (SPD.coord_le_dsq_hv ..) _
  have htri := s.tri p q (q.shear k)
  have hle := s.le q (q.shear k)
  have hsh := dsq_shear_le r q k
  have hρ0 := ρ_nonneg r p q
  have hn0 := s.nonneg p (q.shear k)
  have hnq := s.nonneg q (q.shear k)
  have hB2 : D q (q.shear k) ^ 2 < e ^ 2 := by nlinarith [hle, hsh, hke]
  have hB : D q (q.shear k) < e := by
    have h1 : |D q (q.shear k)| < |e| := sq_lt_sq.mp hB2
    rwa [abs_of_nonneg hnq, abs_of_pos he] at h1
  have hρle : ρ r p q ≤ D p (q.shear k) := by
    have h1 : |ρ r p q| ≤ |D p (q.shear k)| := sq_le_sq.mp hl
    simpa [abs_of_nonneg hρ0, abs_of_nonneg hn0] using h1
  linarith [htri, hB, hρle]

theorem exhaust_null_ch (r : ℝ) (D : Param → Param → ℝ) (s : Shadow r D)
    (h : ∀ p q : Param, (∀ t : ℝ, J r (p.chord q t) = J r p) → D p q ^ 2 = dsq r p q)
    (p q : Param) : D p q ^ 2 = dsq r p q := by
  refine shadow_finish s ?_ p q
  intro g hg v
  have step (i : Fin 2) (u : Vec) (hu : u.1 i + u.2 = 0) : Exact r D g u := by
    intro w
    obtain ⟨k, c, hk⟩ := chart_J_ch s.hr hg i
    rw [← s.shift _ _ k, ← dsq_shear _ _ _ k]
    apply h
    intro t
    rw [← shear_chord, chord_flat_ch,
        ← exp_log (J_pos s.hr ((flat g w).shear k)),
        ← exp_log (J_pos s.hr ((flat g ((1 - t) • w + t • (w + u))).shear k)),
        hk, hk]
    congr 1
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Prod.smul_fst,
      Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
    ring_nf
    linear_combination t * hu
  let u : Vec := (![0, v.1 1 + v.2], 0)
  rw [show v = u + (v - u) by abel]
  apply shadow_span s
  · exact step 0 _ (by simp [u])
  · exact step 1 _ (by
      change (v.1 1 - (v.1 1 + v.2)) + (v.1 1 - (v.1 1 + v.2)) + ((v.2 - 0) + (v.2 - 0)) = 0
      ring)

theorem exhaust_cone_ch (r : ℝ) (D : Param → Param → ℝ) (s : Shadow r D)
    (cone : ∀ p q, J r p * exp (-Real.sqrt (b r) * D p q) ≤ J r q)
    (same : ∀ p q : Param, p.θ = q.θ → D p q ^ 2 = dsq r p q)
    (p q : Param) : D p q ^ 2 = dsq r p q := by
  refine shadow_finish s ?_ p q
  intro g hg v
  have hr := s.hr
  have hb := b_pos hr
  have mono (p q) : log (J r p) - log (J r q) ≤ Real.sqrt (b r) * D p q := by
    have h := log_le_log (mul_pos (J_pos hr _) (exp_pos _)) (cone p q)
    rw [log_mul (J_pos hr p).ne' (exp_pos _).ne', log_exp] at h
    nlinarith
  have dir (i j : Fin 2) (h : i ≠ j) (v : Vec)
      (hy : v.1 j = 0) (hz : v.2 = 2 / r * v.1 i) : Exact r D g v := by
    intro u
    refine le_antisymm (s.le _ _) ?_
    have e : dsq r (flat g u) (flat g (u + v)) = b r * v.1 i ^ 2 := by
      rw [dsq_flat_ch, sum_two h]
      simp [hy, hz, b]
      field_simp [hr.ne']
      try ring
    rw [e]
    obtain ⟨k, c, hk⟩ := chart_J_ch hr hg i
    have h₁ := mono ((flat g u).shear k) ((flat g (u + v)).shear k)
    have h₂ := mono ((flat g (u + v)).shear k) ((flat g u).shear k)
    rw [s.symm] at h₂
    simp only [hk, s.shift, Prod.fst_add, Prod.snd_add, Pi.add_apply, hz] at h₁ h₂
    have hbpos : 0 < b r := hb
    have hsqrt : Real.sqrt (b r) ^ 2 = b r := Real.sq_sqrt hb.le
    have hDn : 0 ≤ D (flat g u) (flat g (u + v)) := s.nonneg _ _
    have hstep : b r * v.1 i = v.1 i + 2 / r * v.1 i := by
      simp [b]; field_simp [hr.ne']; try ring
    have hpos1 : b r * v.1 i ≤ Real.sqrt (b r) * D (flat g u) (flat g (u + v)) := by
      have h := h₂
      linarith [h, hstep]
    have hneg1 : -(b r * v.1 i) ≤ Real.sqrt (b r) * D (flat g u) (flat g (u + v)) := by
      have h := h₁
      linarith [h, hstep]
    have hY0 : 0 ≤ Real.sqrt (b r) * D (flat g u) (flat g (u + v)) :=
      mul_nonneg (Real.sqrt_nonneg _) hDn
    have hxY : |b r * v.1 i| ≤ Real.sqrt (b r) * D (flat g u) (flat g (u + v)) :=
      abs_le.mpr ⟨by linarith [hneg1], hpos1⟩
    have hsq : (b r * v.1 i) ^ 2 ≤ (Real.sqrt (b r) * D (flat g u) (flat g (u + v))) ^ 2 := by
      have h2 := pow_le_pow_left₀ (abs_nonneg (b r * v.1 i)) hxY 2
      rwa [sq_abs] at h2
    have hsq2 : b r * (b r * v.1 i ^ 2) ≤ b r * (D (flat g u) (flat g (u + v))) ^ 2 := by
      have h' : (b r * v.1 i) ^ 2 = b r * (b r * v.1 i ^ 2) := by ring
      have h'' : (Real.sqrt (b r) * D (flat g u) (flat g (u + v))) ^ 2 =
          b r * (D (flat g u) (flat g (u + v))) ^ 2 := by
        rw [mul_pow, hsqrt]
      nlinarith [hsq, h', h'']
    exact le_of_mul_le_mul_left hsq2 hbpos
  have axis (i j : Fin 2) (h : i ≠ j) (v : Vec) (hy : v.1 j = 0) : Exact r D g v := by
    let z : Vec := (v.1, 2 / r * v.1 i)
    rw [show v = z + (v - z) by abel]
    apply shadow_span s
    · exact dir i j h _ (by simp [z, hy]) (by simp [z, mul_add])
    · intro u
      apply same
      simp [flat, ofRow, z]
  let z : Vec := (![v.1 0, 0], 0)
  rw [show v = z + (v - z) by abel]
  exact shadow_span s (axis 0 1 (by decide) _ (by simp [z]))
    (axis 1 0 (by decide) _ (by
      change (v.1 0 - v.1 0) + (v.1 0 - v.1 0) = 0
      ring))

end Conjectures.Bsd.UpperAirBudgetV1.Chamber

theorem Conjectures.Bsd.UpperAbExhaustShadow :
    Conjectures.Bsd.UpperAirBudgetV1.Chamber.AbExhaustShadow := by
  constructor
  · intro r D s h p q
    exact Conjectures.Bsd.UpperAirBudgetV1.Chamber.exhaust_null_ch r D s h p q
  · intro r D s h1 h2 p q
    exact Conjectures.Bsd.UpperAirBudgetV1.Chamber.exhaust_cone_ch r D s h1 h2 p q
