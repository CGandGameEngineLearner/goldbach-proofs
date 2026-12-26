import Mathlib
import Conjectures.Erdos.P99.Part001
import Conjectures.Erdos.P99.Part004
import Conjectures.Erdos.P99.Part047
import Conjectures.Erdos.P99.Part048
import Conjectures.Erdos.P99.Part052

/-!
Port of HAClinton/erdos99-lean (v1.2.0, commit 9b6fb00edb36e2997ea757fab97ef02ad00e53ec)
Copyright 2026 Hunter Clinton. Licensed under the Apache License, Version 2.0.
Includes files from factory-ahmet-demirbas/erdos99-reduction (commit 6ac62e9, Apache-2.0),
which adapts Naveen18888/Erdos-99-Partial (commit d2bab08, Apache-2.0) and a lemma by
sanchan in lefttosolve2/open-math-agents (Apache-2.0).
Statement matches google-deepmind/formal-conjectures ErdosProblems/99 (commit 9097e2f,
Apache-2.0) and the frozen Goldbach task L-erdos-p99.
Adaptations: bundled and split for file-size and file-count limits, comments stripped,
inline FC99 defs, scoped limit options, instance fields exposed directly, root-prefixed
declarations placed at root scope, add-prefixed continuation lines joined, module-local
helper names disambiguated. Mathematical content unchanged.
-/

section -- E99Hoop.Slim.S04.PanRec
open scoped EuclideanGeometry
open Real E99Hoop.PairCert E99Hoop.Sound
namespace E99Hoop.Slim.S04
noncomputable section
namespace Pan_
theorem Bs_ok {R A : ℝ} (hR : R ≤ 1) (hA : 0 < A) (hA' : A < π) (h0 : 1 / 2 ≤ R * Real.sin A) (h1 : R * Real.sin A ≤ 1) :
    |Bs R A| < π / 2 ∧ Real.cos (Bs R A) = R * Real.sin A := by
  by_cases h : R < 1
  · rw [Bs, if_pos h]
    exact (arccos_side h0 h1).2.2
  · have e : R = 1 := le_antisymm hR (not_lt.1 h)
    subst e
    rw [Bs, if_neg h, one_mul, Real.cos_pi_div_two_sub]
    exact ⟨abs_lt.2 ⟨by linarith, by linarith⟩, rfl⟩
theorem stepU_two_pi (ws : List WaveCoef) (t : ℝ) (y : R2d) : stepU ws (t + 2 * π) y = stepU ws t y := by
  rw [stepU, stepU, e_add_two_pi]
theorem sideVal_turn (ws : List WaveCoef) (O : R2d) (r ψ B : ℝ) :
    sideVal ws (O + r • e (ψ + 2 * π)) (ψ + 2 * π + π / 2) B = sideVal ws (O + r • e ψ) (ψ + π / 2) B := by
  rw [sideVal, sideVal, show ψ + 2 * π + π / 2 + B = ψ + π / 2 + B + 2 * π by ring, show ψ + 2 * π + π / 2 - B = ψ + π / 2 - B + 2 * π by ring]
  simp only [stepU_two_pi, e_add_two_pi]
theorem gs_eq (ws : List WaveCoef) (O : R2d) (R : ℝ) {u v ψ A : ℝ} (hu : u = ψ - A) (hv : v = ψ + A) :
    Gs ws O R u v = sideVal ws (O + (R * Real.cos A) • e ψ) (ψ + π / 2) (Bs R A) - R ^ 2 / 2 * Real.sin (2 * A) + √3 / 12 := by
  subst hu hv
  rw [Gs, show (ψ + A - (ψ - A)) / 2 = A by ring, show (ψ - A + (ψ + A)) / 2 = ψ by ring, show ψ + A - (ψ - A) = 2 * A by ring]
theorem sin_sum (A₁ A₂ : ℝ) : Real.sin (2 * A₁) + Real.sin (2 * A₂) + Real.sin (2 * (π - A₁ - A₂)) =
    4 * (Real.sin A₁ * Real.sin A₂ * Real.sin (π - A₁ - A₂)) := by
  have h1 := Real.sin_sq_add_cos_sq A₁
  have h2 := Real.sin_sq_add_cos_sq A₂
  have e1 : Real.sin (π - A₁ - A₂) = Real.sin A₁ * Real.cos A₂ + Real.cos A₁ * Real.sin A₂ := by
    rw [show π - A₁ - A₂ = π - (A₁ + A₂) by ring, Real.sin_pi_sub, Real.sin_add]
  have e2 : Real.cos (π - A₁ - A₂) = -(Real.cos A₁ * Real.cos A₂ - Real.sin A₁ * Real.sin A₂) := by
    rw [show π - A₁ - A₂ = π - (A₁ + A₂) by ring, Real.cos_pi_sub, Real.cos_add]
  rw [Real.sin_two_mul, Real.sin_two_mul, Real.sin_two_mul, e1, e2]
  linear_combination (-2 * Real.sin A₂ * Real.cos A₂) * h1 + (-2 * Real.sin A₁ * Real.cos A₁) * h2
end Pan_
theorem flStmt : FLStmt := by
  intro ws O α b₁ b₂ t h
  obtain ⟨-, -, hR, hR1, -, -, -, -⟩ := h.basic
  obtain ⟨⟨s1, s1'⟩, ⟨s2, s2'⟩, s3, s3'⟩ := h.side
  obtain ⟨h0, h1, h2, h3, hs⟩ := h
  have hpi := Real.pi_pos
  obtain ⟨a1, c1⟩ := Pan_.Bs_ok hR1 (by linarith) (by linarith) s1 s1'
  obtain ⟨a2, c2⟩ := Pan_.Bs_ok hR1 (by linarith) (by linarith) s2 s2'
  obtain ⟨a3, c3⟩ := Pan_.Bs_ok hR1 (by linarith) (by linarith) s3 s3'
  have g2 := Pan_.gs_eq ws O (circR α) (u := t) (v := t + 2 * α + 2 * b₂) (ψ := t + (α + b₂)) (A := α + b₂) (by ring) (by ring)
  have g3 := Pan_.gs_eq ws O (circR α) (u := t + 2 * α + 2 * b₂) (v := t - 2 * α - 2 * b₁ + 2 * π) (ψ := t + b₂ - b₁ + π)
    (A := π - (α + b₁) - (α + b₂)) (by ring) (by ring)
  have g1 := Pan_.gs_eq ws O (circR α) (u := t - 2 * α - 2 * b₁) (v := t) (ψ := t - (α + b₁)) (A := α + b₁) (by ring) (by ring)
  have hc := circSum_sides ws O (t + 2 * α + 2 * b₂) α hs a1 a2 a3 c1 c2 c3
  rw [show t + 2 * α + 2 * b₂ + (π - (α + b₁) - (α + b₂)) = t + b₂ - b₁ + π by ring,
    show t + 2 * α + 2 * b₂ + 2 * (π - (α + b₁) - (α + b₂)) + (α + b₁) = t - (α + b₁) + 2 * π by ring,
    show t + 2 * α + 2 * b₂ + 2 * (π - (α + b₁) - (α + b₂)) + 2 * (α + b₁) + (α + b₂) = t + (α + b₂) + 2 * π by ring,
    Pan_.sideVal_turn, Pan_.sideVal_turn] at hc
  have hx := Pan_.sin_sum (α + b₁) (α + b₂)
  rw [fL, g1, g2, g3, hc, excess]
  linear_combination (-(circR α ^ 2 / 2)) * hx
namespace Pan_
theorem LocalFour.mono {f : ℝ → ℝ} {p q p' q' M : ℝ} (h : LocalFour f p q M) (hp : p ≤ p') (hq : q' ≤ q) : LocalFour f p' q' M := by
  obtain ⟨F1, F2, F3, F4, hc, hb⟩ := h
  exact ⟨F1, F2, F3, F4, hc, fun s h1 h2 => hb s (hp.trans h1) (h2.trans hq)⟩
theorem SideFour.mono {ws : List WaveCoef} {O : R2d} {R lo hi lo' hi' M : ℝ} (h : SideFour ws O R lo hi M) (h1 : lo ≤ lo') (h2 : hi' ≤ hi) :
    SideFour ws O R lo' hi' M :=
  ⟨fun u => LocalFour.mono (h.1 u) (by linarith) (by linarith), fun v => LocalFour.mono (h.2 v) (by linarith) (by linarith)⟩
theorem errL_mono (C : StepConst) {M α d K K' ν ν' L L' : ℝ} (n : ℕ) (hM : 0 ≤ M) (hν0 : 0 ≤ ν) (hL0 : 0 ≤ L) (hK : K ≤ K') (hν : ν ≤ ν') (hL : L ≤ L') :
    errL C M α n d K ν L ≤ errL C M α n d K' ν' L' := by
  have h1 : K + ν * L ≤ K' + ν' * L' := add_le_add hK (mul_le_mul hν hL hL0 (hν0.trans hν))
  have h2 : 5 / 3 * (K + ν * L) ≤ 5 / 3 * (K' + ν' * L') := mul_le_mul_of_nonneg_left h1 (by norm_num)
  have h3 : 5 / 3 * (K + ν * L) * d ^ 4 * M ≤ 5 / 3 * (K' + ν' * L') * d ^ 4 * M :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 (by positivity)) hM
  rw [errL, errL]
  linarith
theorem mem_L (p : Pan) {ρ σ : Row} (h1 : ρ ∈ p.rx) (h2 : σ ∈ p.ry) : (ρ, σ) ∈ p.L := by
  rw [Pan.L, List.mem_flatMap]
  exact ⟨ρ, h1, List.mem_map.2 ⟨σ, h2, rfl⟩⟩
theorem cell_claim (hC : CellLe) (hP : PosStmt) {ws : List WaveCoef} {C : StepConst} {s : List ℤ} {N D : ℕ} (hN : s.length + D ≤ N)
    (hs : ∀ i ≤ D, 0 < kb s i) (hD : ∀ w ∈ ws, w.p.natAbs ≤ D ∧ w.q.natAbs ≤ D) (hF : FourBounds (ws.map (chg s)) C) {p : Pan} {m' : ℕ}
    (hH : p.Holds (ws.map (chg s)) N) (hn : 0 < p.n) {α : ℝ} (hα : π / 6 + ang p.a = α) {M₁ M₃ : ℝ} (hM₁ : 0 ≤ M₁) (hM₃ : 0 ≤ M₃)
    (S1 : ∀ O : R2d, SideFour (ws.map (chg s)) O (circR α) (2 * α + 2 * ang p.g * min (p.lx : ℝ) (p.ly : ℝ))
      (2 * α + 2 * ang p.g * max (p.hx : ℝ) (p.hy : ℝ)) M₁)
    (S3 : ∀ O : R2d, SideFour (ws.map (chg s)) O (circR α) (2 * π - 4 * α - 2 * ang p.g * ((p.hx : ℝ) + (p.hy : ℝ)))
      (2 * π - 4 * α - 2 * ang p.g * ((p.lx : ℝ) + (p.ly : ℝ))) M₃)
    (hE : (m' : ℝ) / 2 ^ 60 + errL C (M₁ + M₃) α p.n (2 * ang p.g) ((p.Kx : ℝ) / 1152) ((p.νx : ℝ) / 9) ((p.Ky : ℝ) / 1152) ≤ (p.m : ℝ) / 2 ^ 60)
    {rx ry : List Row} {P Q Kx νx P' Q' Ky νy : ℝ} {lx hx ly hy : ℤ} (Rx : Rule rx P Q Kx νx lx hx) (Ry : Rule ry P' Q' Ky νy ly hy)
    (kx0 : 0 ≤ Kx) (kx : Kx ≤ (p.Kx : ℝ) / 1152) (nx0 : 0 ≤ νx) (nx : νx ≤ (p.νx : ℝ) / 9) (ky0 : 0 ≤ Ky) (ky : Ky ≤ (p.Ky : ℝ) / 1152)
    (ilx : (p.lx : ℤ) ≤ lx) (ihx : hx ≤ (p.hx : ℤ)) (ily : (p.ly : ℤ) ≤ ly) (ihy : hy ≤ (p.hy : ℤ))
    (hrx : ∀ ρ ∈ rx, ρ ∈ p.rx) (hry : ∀ σ ∈ ry, σ ∈ p.ry) {X Y b₁ b₂ : ℝ} (X0 : P ≤ X) (X1 : X ≤ Q) (Y0 : P' ≤ Y) (Y1 : Y ≤ Q')
    (e1 : ang p.g * X = b₁) (e2 : ang p.g * Y = b₂) (hsh : AngleShape α (α + b₁) (α + b₂) (π - (α + b₁) - (α + b₂))) :
    Tree_.RClaim (tablePhi ws) (ang p.a) b₁ b₂ ((m' : ℝ) / 2 ^ 60) := by
  rw [Tree_.RClaim, Claim, hα]
  rw [Pan.Holds, LevelTests, hα] at hH
  obtain ⟨ω₀, hT⟩ := hH
  intro O ω
  refine hP s N D hN hs ws hD _ _ _ ω _ (fun x y hx0 hy0 => ?_) O
  have ht := hT x y hx0 hy0
  have hd : 0 ≤ 2 * ang p.g := by linarith [Tree_.ang_nonneg p.g]
  have jlx : (p.lx : ℝ) ≤ (lx : ℝ) := by exact_mod_cast ilx
  have jhx : (hx : ℝ) ≤ (p.hx : ℝ) := by exact_mod_cast ihx
  have jly : (p.ly : ℝ) ≤ (ly : ℝ) := by exact_mod_cast ily
  have jhy : (hy : ℝ) ≤ (p.hy : ℝ) := by exact_mod_cast ihy
  have q1 := mul_le_mul_of_nonneg_left (min_le_min jlx jly) hd
  have q2 := mul_le_mul_of_nonneg_left (max_le_max jhx jhy) hd
  have q3 := mul_le_mul_of_nonneg_left (add_le_add jhx jhy) hd
  have q4 := mul_le_mul_of_nonneg_left (add_le_add jlx jly) hd
  have hsh' : AngleShape α (α + 2 * ang p.g * X / 2) (α + 2 * ang p.g * Y / 2) (π - (α + 2 * ang p.g * X / 2) - (α + 2 * ang p.g * Y / 2)) := by
    rw [show 2 * ang p.g * X / 2 = b₁ by linarith, show 2 * ang p.g * Y / 2 = b₂ by linarith]
    exact hsh
  have k := hC (ws.map (chg s)) C hF α (gridN N x y) ω₀ ((p.m : ℝ) / 2 ^ 60) M₁ M₃ p.n p.g rx ry P Q Kx νx P' Q' Ky νy lx hx ly hy hn Rx Ry kx0 nx0 ky0
    hM₁ hM₃ (SideFour.mono (S1 _) (by linarith) (by linarith)) (SideFour.mono (S3 _) (by linarith) (by linarith))
    (fun ρ hρ σ hσ t => ht (ρ, σ) (mem_L p (hrx ρ hρ) (hry σ hσ)) t) (ω - 2 * α - 2 * b₂) X Y X0 X1 Y0 Y1 hsh'
  have f := flStmt (ws.map (chg s)) (gridN N x y) α b₁ b₂ (ω - 2 * α - 2 * b₂) hsh
  rw [show ω - 2 * α - 2 * b₂ + 2 * α + 2 * b₂ = ω by ring] at f
  rw [show 2 * ang p.g * X = 2 * b₁ by linarith, show 2 * ang p.g * Y = 2 * b₂ by linarith, f] at k
  have hm := errL_mono C (α := α) (d := 2 * ang p.g) p.n (add_nonneg hM₁ hM₃) nx0 ky0 kx nx ky
  linarith
theorem mem_raw {j₀ j₁ : ℕ} (h : j₀ = 0) : Row.raw 0 ∈ rowsR j₀ j₁ := by
  rw [rowsR, if_pos h]
  exact List.mem_append_left _ List.mem_cons_self
theorem mem_clamp {j₀ j₁ : ℕ} (h : j₀ = 0 ∨ j₀ = 1) : Row.clamp ∈ rowsR j₀ j₁ := by
  rcases h with rfl | rfl
  · rw [rowsR, if_pos rfl]
    exact List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self)
  · rw [rowsR, if_neg one_ne_zero, if_pos rfl]
    exact List.mem_append_left _ List.mem_cons_self
theorem mem_ctl {j₀ j₁ : ℕ} {z : ℤ} (h1 : 1 ≤ z) (h2 : (j₀ : ℤ) ≤ z + 1) (h3 : z ≤ (j₁ : ℤ) + 2) : Row.ctl z ∈ rowsR j₀ j₁ := by
  obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ z)
  rw [rowsR]
  refine List.mem_append_right _ (List.mem_map.2 ⟨i - max 1 (j₀ - 1), List.mem_range.2 (by omega), ?_⟩)
  have e : max 1 (j₀ - 1) + (i - max 1 (j₀ - 1)) = i := by omega
  simp only [e]
theorem cellRule (h0 : Rule (rowsOf 0) 0 1 (1 / 24) 2 0 3) (h1 : Rule (rowsOf 1) 1 2 (35 / 1152) 2 0 4)
    (h2 : ∀ j : ℕ, 2 ≤ j → Rule (rowsOf j) j (j + 1) (35 / 1152) (5 / 3) (j - 2) (j + 3)) {j₀ j₁ : ℕ} (hj : j₀ ≤ j₁) {X : ℝ}
    (hX0 : (j₀ : ℝ) ≤ X) (hX1 : X ≤ (j₁ : ℝ) + 1) :
    ∃ (rows : List Row) (P Q K ν : ℝ) (lo hi : ℤ), Rule rows P Q K ν lo hi ∧ 0 ≤ K ∧ K ≤ ((if j₀ = 0 then 48 else 35 : ℕ) : ℝ) / 1152 ∧ 0 ≤ ν ∧
      ν ≤ ((if j₀ ≤ 1 then 18 else 15 : ℕ) : ℝ) / 9 ∧ ((j₀ - 2 : ℕ) : ℤ) ≤ lo ∧ hi ≤ ((j₁ + 3 : ℕ) : ℤ) ∧ (∀ r ∈ rows, r ∈ rowsR j₀ j₁) ∧
      P ≤ X ∧ X ≤ Q := by
  have hXn : 0 ≤ X := (Nat.cast_nonneg j₀).trans hX0
  obtain ⟨j, a0, a1, x0, x1⟩ : ∃ j : ℕ, j₀ ≤ j ∧ j ≤ j₁ ∧ (j : ℝ) ≤ X ∧ X ≤ (j : ℝ) + 1 := by
    rcases le_total ⌊X⌋₊ j₁ with h | h
    · exact ⟨⌊X⌋₊, Nat.le_floor hX0, h, Nat.floor_le hXn, (Nat.lt_floor_add_one X).le⟩
    · exact ⟨j₁, hj, le_refl _, (Nat.cast_le.2 h).trans (Nat.floor_le hXn), hX1⟩
  obtain rfl | rfl | j2 : j = 0 ∨ j = 1 ∨ 2 ≤ j := by omega
  · obtain rfl : j₀ = 0 := by omega
    refine ⟨_, _, _, _, _, _, _, h0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by omega, ?_, by simpa using x0, by simpa using x1⟩
    intro r hr
    rw [rowsOf, if_pos rfl] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact mem_raw rfl
    · exact mem_clamp (Or.inl rfl)
    · exact mem_ctl (by omega) (by omega) (by omega)
    · exact mem_ctl (by omega) (by omega) (by omega)
  · have x1' : X ≤ 2 := by
      push_cast at x1
      linarith
    refine ⟨_, _, _, _, _, _, _, h1, by norm_num, by split_ifs <;> norm_num, by norm_num, by rw [if_pos a0]; norm_num, by omega, by omega, ?_,
      by simpa using x0, x1'⟩
    intro r hr
    rw [rowsOf, if_neg one_ne_zero, if_pos rfl] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact mem_clamp (by omega)
    · exact mem_ctl (by omega) (by omega) (by omega)
    · exact mem_ctl (by omega) (by omega) (by omega)
    · exact mem_ctl (by omega) (by omega) (by omega)
  · refine ⟨_, _, _, _, _, _, _, h2 j j2, by norm_num, by split_ifs <;> norm_num, by norm_num, by split_ifs <;> norm_num, by omega, by omega, ?_, x0, x1⟩
    intro r hr
    rw [rowsOf, if_neg (show ¬j = 0 by omega), if_neg (show ¬j = 1 by omega)] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact mem_ctl (by omega) (by omega) (by omega)
    · exact mem_ctl (by omega) (by omega) (by omega)
    · exact mem_ctl (by omega) (by omega) (by omega)
    · exact mem_ctl (by omega) (by omega) (by omega)
theorem ang_mul' (g k : ℕ) : ang (g * k) = ang g * (k : ℝ) := by rw [mul_comm g, Tree_.ang_mul, mul_comm]
end Pan_
theorem panStmt (hC : CellLe) (hS : SideFourStmt) (hP : PosStmt) (h0 : Rule (rowsOf 0) 0 1 (1 / 24) 2 0 3)
    (h1 : Rule (rowsOf 1) 1 2 (35 / 1152) 2 0 4)
    (h2 : ∀ j : ℕ, 2 ≤ j → Rule (rowsOf j) j (j + 1) (35 / 1152) (5 / 3) (j - 2) (j + 3)) : PanStmt := by
  intro ws C s N D hN hs hD hk hF p m' hH hE
  obtain ⟨hn, hg, ha, hj, hk', hle, M₁, M₃, hM₁, hM₃, L1, L3, hm⟩ := hE
  intro y z hy0 hy1 hz0 hz1 hsum
  have ra : (p.toRec m').a = p.a := by
    unfold Pan.toRec
    split_ifs <;> rfl
  have rm : (p.toRec m').m = m' := by
    unfold Pan.toRec
    split_ifs <;> rfl
  rw [ra] at hsum ⊢
  rw [rm]
  have y0 : 0 ≤ y := (Tree_.ang_nonneg _).trans hy0
  have z0 : 0 ≤ z := (Tree_.ang_nonneg _).trans hz0
  have a0 := Tree_.ang_nonneg p.a
  have g0 : 0 < ang p.g := Tree_.ang_pos hg
  have hpi := Real.pi_pos
  obtain ⟨α, hα⟩ : ∃ α : ℝ, π / 6 + ang p.a = α := ⟨_, rfl⟩
  have hsh : AngleShape α (α + y) (α + z) (π - (α + y) - (α + z)) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  obtain ⟨-, -, hR, hR1, -, -, -, -⟩ := hsh.basic
  rw [hα] at L1 L3 hm
  have hkw : ∀ w ∈ ws.map (chg s), 2 / √3 ≤ ‖w.k‖ := by
    intro w hw
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hw
    exact hk v hv
  have hlx : p.lx ≤ p.hx := by
    unfold Pan.lx Pan.hx
    split_ifs <;> omega
  have hly : p.ly ≤ p.hy := by
    unfold Pan.ly Pan.hy
    split_ifs <;> omega
  have hle' : 2 * p.a + p.g * (p.lx + p.ly) ≤ 4 * 2 ^ 20 :=
    (Nat.add_le_add_left (Nat.mul_le_mul_left p.g (Nat.add_le_add hlx hly)) _).trans hle
  have u1 : ∀ k : ℕ, 2 * ang (2 ^ 20 + p.a + p.g * k) = 2 * α + 2 * ang p.g * (k : ℝ) := by
    intro k
    rw [Tree_.ang_add, Tree_.ang_add, Tree_.ang_full, Pan_.ang_mul', ← hα]
    ring
  have u3 : ∀ k l : ℕ, 2 * p.a + p.g * (k + l) ≤ 4 * 2 ^ 20 →
      2 * ang (4 * 2 ^ 20 - (2 * p.a + p.g * (k + l))) = 2 * π - 4 * α - 2 * ang p.g * ((k : ℝ) + (l : ℝ)) := by
    intro k l h
    rw [Tree_.ang_sub h, Tree_.ang_mul 4, Tree_.ang_full, Tree_.ang_add, Tree_.ang_mul 2, Pan_.ang_mul', ← hα]
    push_cast
    ring
  have S1 : ∀ O : R2d, SideFour (ws.map (chg s)) O (circR α) (2 * α + 2 * ang p.g * min (p.lx : ℝ) (p.ly : ℝ))
      (2 * α + 2 * ang p.g * max (p.hx : ℝ) (p.hy : ℝ)) M₁ := by
    intro O
    have h := hS _ C hF hkw O _ _ _ M₁ hR hR1 L1
    rw [u1, u1, Nat.cast_min, Nat.cast_max] at h
    exact h
  have S3 : ∀ O : R2d, SideFour (ws.map (chg s)) O (circR α) (2 * π - 4 * α - 2 * ang p.g * ((p.hx : ℝ) + (p.hy : ℝ)))
      (2 * π - 4 * α - 2 * ang p.g * ((p.lx : ℝ) + (p.ly : ℝ))) M₃ := by
    intro O
    have h := hS _ C hF hkw O _ _ _ M₃ hR hR1 L3
    rw [u3 _ _ hle, u3 _ _ hle'] at h
    exact h
  have ex : ang p.g * (y / ang p.g) = y := mul_div_cancel₀ _ g0.ne'
  have ez : ang p.g * (z / ang p.g) = z := mul_div_cancel₀ _ g0.ne'
  have lo : ∀ {k : ℕ} {x : ℝ}, ang (p.g * k) ≤ x → (k : ℝ) ≤ x / ang p.g := by
    intro k x h
    rw [Pan_.ang_mul'] at h
    rw [le_div_iff₀ g0]
    linarith
  have up : ∀ {k : ℕ} {x : ℝ}, x ≤ ang (p.g * k) → x / ang p.g ≤ (k : ℝ) := by
    intro k x h
    rw [Pan_.ang_mul'] at h
    rw [div_le_iff₀ g0]
    linarith
  by_cases k0 : p.kind = 0
  · rw [Pan.toRec, if_pos k0] at hy0 hy1 hz0 hz1
    have y1 := up hy1
    have z1 := up hz1
    rw [Nat.cast_add, Nat.cast_one] at y1 z1
    obtain ⟨rx, P, Q, Kx, νx, lx, hx, Rx, kx0, kx, nx0, nx, ilx, ihx, hrx, X0, X1⟩ := Pan_.cellRule h0 h1 h2 hj (lo hy0) y1
    obtain ⟨ry, P', Q', Ky, νy, ly, hy, Ry, ky0, ky, -, -, ily, ihy, hry, Y0, Y1⟩ := Pan_.cellRule h0 h1 h2 hk' (lo hz0) z1
    refine Pan_.cell_claim hC hP hN hs hD hF hH hn hα hM₁ hM₃ S1 S3 hm Rx Ry kx0 ?_ nx0 ?_ ky0 ?_ ?_ ?_ ?_ ?_ ?_ ?_ X0 X1 Y0 Y1 ex ez hsh
    · rw [Pan.Kx, if_pos k0]
      exact kx
    · rw [Pan.νx, if_pos k0]
      exact nx
    · rw [Pan.Ky, if_pos k0]
      exact ky
    · rw [Pan.lx, if_pos k0]
      exact ilx
    · rw [Pan.hx, if_pos k0]
      exact ihx
    · rw [Pan.ly, if_pos k0]
      exact ily
    · rw [Pan.hy, if_pos k0]
      exact ihy
    · rw [Pan.rx, if_pos k0]
      exact hrx
    · rw [Pan.ry, if_pos k0]
      exact hry
  · by_cases k1 : p.kind = 1
    · rw [Pan.toRec, if_neg k0, if_pos k1] at hy0 hy1 hz0 hz1
      have y1 := up hy1
      have z1 := up hz1
      rw [Nat.cast_ofNat] at y1 z1
      refine Pan_.cell_claim hC hP hN hs hD hF hH hn hα hM₁ hM₃ S1 S3 hm rule_T2 rule_T3 (by norm_num) ?_ (by norm_num) ?_ (by norm_num) ?_ ?_ ?_ ?_ ?_
        ?_ ?_ (div_nonneg y0 g0.le) y1 (div_nonneg z0 g0.le) z1 ex ez hsh
      · rw [Pan.Kx, if_neg k0, if_pos k1]
        norm_num
      · rw [Pan.νx, if_neg k0, if_pos k1]
        norm_num
      · rw [Pan.Ky, if_neg k0, if_pos k1]
        norm_num
      · rw [Pan.lx, if_neg k0, if_pos k1]
        norm_num
      · rw [Pan.hx, if_neg k0, if_pos k1]
        norm_num
      · rw [Pan.ly, if_neg k0, if_pos k1]
        norm_num
      · rw [Pan.hy, if_neg k0, if_pos k1]
        norm_num
      · rw [Pan.rx, if_neg k0, if_pos k1]
        exact fun _ h => h
      · rw [Pan.ry, if_neg k0, if_pos k1]
        exact fun _ h => h
    · rw [Pan.toRec, if_neg k0, if_neg k1] at hy0 hy1 hz0 hz1
      refine Pan_.cell_claim hC hP hN hs hD hF hH hn hα hM₁ hM₃ S1 S3 hm (rule_raw (p.j₀ : ℤ)) (rule_raw (p.k₀ : ℤ)) (le_refl _) ?_ zero_le_one ?_
        (le_refl _) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ex ez hsh
      · positivity
      · rw [Pan.νx, if_neg k0, if_neg k1]
        norm_num
      · positivity
      · rw [Pan.lx, if_neg k0, if_neg k1]
      · rw [Pan.hx, if_neg k0, if_neg k1]
      · rw [Pan.ly, if_neg k0, if_neg k1]
      · rw [Pan.hy, if_neg k0, if_neg k1]
      · rw [Pan.rx, if_neg k0, if_neg k1]
        exact fun _ h => h
      · rw [Pan.ry, if_neg k0, if_neg k1]
        exact fun _ h => h
      · rw [Int.cast_natCast]
        exact lo hy0
      · rw [Int.cast_natCast]
        exact up hy1
      · rw [Int.cast_natCast]
        exact lo hz0
      · rw [Int.cast_natCast]
        exact up hz1
end
end E99Hoop.Slim.S04
end

section -- E99Hoop.Slim.S02.KF
open scoped EuclideanGeometry
open Real
namespace E99Hoop.Slim.S02.Kn
open E99Hoop.PairCert
noncomputable section
variable (K : List ℕ) (Q : Par) (k : CP)
def kn (i : Nat) : Nat := nthL 1 K i
def kz : Nat := Nat.mul (kn K 0) (kn K 0)
def kk (w : IntWave) : Nat := Nat.mul (kn K (Int.natAbs w.p)) (kn K (Int.natAbs w.q))
def mu (w : IntWave) : Nat := Nat.div (Nat.mul (Nat.pow 2 k.a) (kz K)) (kk K w)
def poleN (w : IntWave) (z : Nat) : Nat :=
  (fun D : Nat => Nat.div (Nat.add (Nat.mul (Nat.mul (Nat.mul 2 z) (kz K)) (Nat.mul 7952612221854180428156873215033002147388781540663 (Nat.pow 2 k.sm))) D) (Nat.mul 2 D))
    (Nat.mul (Nat.mul 3 (kk K w)) (Nat.pow 2 180))
def poleR (h : Nat) (w : IntWave) (x : ℤ) : Nat :=
  catL (Nat.mul k.F h) (mapL (fun j : ℤ => (fun z : ℤ => Nat.sub (Nat.add (Nat.pow 2 k.sm) (poleN K k w (Int.toNat z))) (poleN K k w (Int.toNat (Int.neg z)))) (Int.mul x j)) (jas w))
def rowO (h r : Nat) (w : IntWave) (x : ℤ) (l : List Nat) : Nat :=
  @Nat.rec (fun _ => Nat)
    (Nat.sub (Nat.add (join Q k l) (poleR K k h w x)) (Nat.add (Nat.mul (Nat.sub (Nat.pow 2 (Nat.sub (Nat.sub Q.F 2) (Nat.sub (Nat.add Q.sm (Nat.add Q.se 1)) Q.sx))) (Nat.pow 2 k.sm)) (rep k.F (Nat.mul h 6)))
      (Nat.mul (Nat.pow 2 k.sm) (rep (Nat.mul k.F h) 6))))
    (fun _ _ => Nat.sub (join Q k l) (Nat.mul (Nat.sub (Nat.pow 2 (Nat.sub (Nat.sub Q.F 2) (Nat.sub (Nat.add Q.sm (Nat.add Q.se 1)) Q.sx))) (Nat.pow 2 k.sm)) (rep k.F (Nat.mul h 6)))) r
def waveF (h r : Nat) (R : List Pr) (w : IntWave) (e : List Pr) : Pr :=
  (fun l : List Pr => Pr.mk (rowO K Q k h r w w.c.1 (mapL Pr.re l)) (rowO K Q k h r w w.c.2 (mapL Pr.im l)))
    (cuts Q (Pr.mk (rowG Q k h R (coefs (fun z : ℤ × ℤ => z.2) w) (mu K k w)) (rowG Q k h R (coefs (fun z : ℤ × ℤ => Int.neg z.1) w) (mu K k w))) e)
def classF (G : Glob) (gs : List (List IntWave)) (co si N mm h r : Nat) : List (List Pr) :=
  (fun (R : List Pr) (o : Off) =>
    zipL (fun (g : List IntWave) (e : List (List Pr)) => zipL (waveF K Q k h r R) g e) gs
      (eTable Q.con G.groups (mapL (powers Q.con G.cs G.sn G.cl G.sl G.one G.zero) (wChunks Q.con G.sinT G.cosT o.x1 o.x2))))
    (baseR Q k co si N mm h r) (offF Q (Nat.mul r (Nat.pow 2 (Nat.sub 20 Q.L))))
def circK (G : Glob) (gs : List (List IntWave)) : Circ :=
  (fun (q : Pr) (N n : Nat) => (fun co si : Nat => mapL (classF K Q k G gs co si N (Nat.div N n) (Nat.div n 6)) (iota 0 (Nat.div N n)))
      (rowC k.F0 (Nat.pow 2 k.s) (Nat.mul k.b0 k.m0) q.re q.im) (rowSn k.F0 (Nat.pow 2 k.s) (Nat.mul k.b0 k.m0) q.re q.im))
    (quarter k.F0 (Nat.pow 2 k.s) Q.L k.b0 k.m0) (Nat.mul 12 (Nat.pow 2 Q.L)) (Nat.mul Q.c Q.nc)
def lam (w : IntWave) : ℝ := (kz K : ℝ) / (kk K w : ℝ)
def gpart (f : ℤ × ℤ → ℤ) (w : IntWave) (β : ℝ) : ℝ := lam K w / 2 ^ 21 * ∑ m ∈ Finset.range 7, (((coefs f w).getD m 0 : ℤ) : ℝ) * bv β m
def poleV (w : IntWave) (x : ℤ) (a : ℕ) : ℝ := lam K w * x * (((jas w).getD a 0 : ℤ) : ℝ) * (π / √3) / 2 ^ 20
def nm (s : List ℤ) (n : ℕ) : ℤ := ((List.range s.length).map fun j : ℕ => s.getD j 0 * s.getD (j + n) 0).sum
structure WOK (s : List ℤ) (w : IntWave) : Prop where
  p0 : 0 ≤ w.p
  deg : w.α.length = 3
  sI : ((coefs fI w).map Int.natAbs).sum ≤ 147456
  sN : ((coefs fN w).map Int.natAbs).sum ≤ 147456
  n0 : nm s 0 = kn K 0
  np : nm s w.p.natAbs = kn K w.p.natAbs
  nq : nm s w.q.natAbs = kn K w.q.natAbs
  k0 : 0 < kn K 0
  kpos : 0 < kk K w
  lam6 : 5 * kz K ≤ 6 * kk K w
instance (s : List ℤ) (w : IntWave) : Decidable (WOK K s w) :=
  decidable_of_iff (0 ≤ w.p ∧ w.α.length = 3 ∧ ((coefs fI w).map Int.natAbs).sum ≤ 147456 ∧ ((coefs fN w).map Int.natAbs).sum ≤ 147456 ∧ nm s 0 = kn K 0 ∧
      nm s w.p.natAbs = kn K w.p.natAbs ∧ nm s w.q.natAbs = kn K w.q.natAbs ∧ 0 < kn K 0 ∧ 0 < kk K w ∧ 5 * kz K ≤ 6 * kk K w)
    ⟨fun ⟨a, b, c, d, e, f, g, h, i, j⟩ => ⟨a, b, c, d, e, f, g, h, i, j⟩, fun ⟨a, b, c, d, e, f, g, h, i, j⟩ => ⟨a, b, c, d, e, f, g, h, i, j⟩⟩
def groupsC (s : List ℤ) (T : List IntWave) : List (List WaveCoef) := (groupsI T).map fun g : List IntWave => g.map fun r : IntWave => S04.chg s r.toCoef
theorem groupsC_getD (s : List ℤ) (T : List IntWave) (p : ℕ) : (groupsC s T).getD p [] = ((groupsI T).getD p []).map fun r : IntWave => S04.chg s r.toCoef :=
  List.getD_map (groupsI T) [] (fun g : List IntWave => g.map fun r : IntWave => S04.chg s r.toCoef)
theorem groupsC_flatten (s : List ℤ) (T : List IntWave) : (groupsC s T).flatten = (groupsI T).flatten.map fun r : IntWave => S04.chg s r.toCoef := by
  rw [groupsC, List.map_flatten]
end
end E99Hoop.Slim.S02.Kn
end

section -- E99Hoop.Slim.S04.FB5
open scoped EuclideanGeometry
open Real E99Hoop.PairCert E99Hoop.Sound E99Hoop.Sound.Bounds
namespace E99Hoop.Slim.S04
noncomputable section
structure StepConst5 where
  c50 : ℝ
  c41 : ℝ
  c32 : ℝ
  c23 : ℝ
  c14 : ℝ
  c05 : ℝ
  c30 : ℝ
  c20 : ℝ
  c10 : ℝ
  c00 : ℝ
structure FiveLow (ws : List WaveCoef) (C : StepConst5) : Prop where
  k41 : ∀ t : ℝ, derivSum ws 4 1 t ≤ C.c41
  k32 : ∀ t : ℝ, derivSum ws 3 2 t ≤ C.c32
  k23 : ∀ t : ℝ, derivSum ws 2 3 t ≤ C.c23
  k14 : ∀ t : ℝ, derivSum ws 1 4 t ≤ C.c14
  k05 : ∀ t : ℝ, derivSum ws 0 5 t ≤ C.c05
  k30 : ∀ t : ℝ, derivSum ws 3 0 t ≤ C.c30
  k20 : ∀ t : ℝ, derivSum ws 2 0 t ≤ C.c20
  k10 : ∀ t : ℝ, derivSum ws 1 0 t ≤ C.c10
  k00 : ∀ t : ℝ, derivSum ws 0 0 t ≤ C.c00
structure FiveBounds (ws : List WaveCoef) (C : StepConst5) : Prop extends FiveLow ws C where
  k50 : ∀ t : ℝ, derivSum ws 5 0 t ≤ C.c50
namespace FB_
theorem key_le {T : List IntWave} {keys : List Key} {ns : List (ℤ × ℕ)} (hns : spans ns) (hT : ∀ r ∈ T, RowOK r ∧ RowN r)
    (hok : ∀ n ∈ ns, nodeOK T keys n = true) {κ : Key} (hκ : κ ∈ keys) {j i : ℕ} {m c : ℝ} (hk : KeyOK T κ j i true m c) (hj : j ≤ 4)
    (hm : ∀ t : ℝ, wsum (gw i true) T (j + 2) t ≤ m) (t : ℝ) : wsum (gw i true) T j t ≤ c := by
  have hT1 : ∀ r ∈ T, RowOK r := fun r hr => (hT r hr).1
  obtain ⟨rfl, h2, h3, h4⟩ := hk
  have h5 := grid hns hok hT1 (fun r hr t => polSize (hT r hr).2 t) (fun r hr => gw_nonneg (hT1 r hr) i true) (wN i true)
    (fun r hr => gw_le (hT1 r hr) i true) hκ hj h2 h3 hm t
  exact le_of_mul_le_mul_right (h5.trans h4) (by positivity)
theorem gw_two {T : List IntWave} (hT : ∀ r ∈ T, RowOK r ∧ RowN r) (i : ℕ) (r : IntWave) (hr : r ∈ T) : gw (i + 2) true r ≤ 158 * gw i true r := by
  have h1 := norm_k_sq r.toCoef
  rw [show ((r.toCoef.p * r.toCoef.p - r.toCoef.p * r.toCoef.q + r.toCoef.q * r.toCoef.q : ℤ) : ℝ) = (nn r : ℝ) from (nn_cast r).symm] at h1
  have h2 : nn r ≤ 12 := by
    have := (hT r hr).2
    simp only [RowN, List.mem_cons, List.not_mem_nil, or_false] at this
    omega
  have h4 : ((nn r : ℕ) : ℝ) ≤ 12 := by exact_mod_cast h2
  have h5 := Real.pi_lt_d4
  have h7 : (π * ‖r.toCoef.k‖) ^ 2 ≤ 158 := by
    have h8 : π ^ 2 ≤ 3.1416 ^ 2 := pow_le_pow_left₀ Real.pi_pos.le h5.le 2
    rw [mul_pow, h1]
    norm_num at h8
    nlinarith [sq_nonneg π]
  have h9 : gw (i + 2) true r = (π * ‖r.toCoef.k‖) ^ 2 * gw i true r := by
    simp only [Bounds.gw, pow_succ]
    ring
  rw [h9]
  exact mul_le_mul_of_nonneg_right h7 (gw_nonneg (hT r hr).1 i true)
theorem apr_le {T : List IntWave} (hT : ∀ r ∈ T, RowOK r ∧ RowN r) (i j M : ℕ) (hj : j < 7)
    (h : (T.map fun r => wN i true r * apW r j).sum ≤ M * 2 ^ 54) (t : ℝ) : wsum (gw i true) T j t ≤ M := by
  have h1 : wsum (gw i true) T j t * 2 ^ 54 ≤ (M : ℝ) * 2 ^ 54 := (apW_sum T hT i true j hj t).trans (by exact_mod_cast h)
  exact le_of_mul_le_mul_right h1 (by positivity)
theorem fiveLow_of_check {T : List IntWave} {C : StepConst5} {c4 : ℝ} {ns : List (ℤ × ℕ)} (hns : spans ns) (hT : ∀ r ∈ T, RowOK r ∧ RowN r)
    {c41 c32 c23 c14 c05 c30 c20 c10 c00 : Key} (hok : ∀ n ∈ ns, nodeOK T [c41, c32, c23, c14, c05, c30, c20, c10, c00] n = true) (M61 M52 M50 : ℕ)
    (h61 : (T.map fun r => wN 1 true r * apW r 6).sum ≤ M61 * 2 ^ 54) (h52 : (T.map fun r => wN 2 true r * apW r 5).sum ≤ M52 * 2 ^ 54)
    (h50 : (T.map fun r => wN 0 true r * apW r 5).sum ≤ M50 * 2 ^ 54) (h40 : ∀ t : ℝ, derivSum ((T.map IntWave.toCoef).map changed) 4 0 t ≤ c4)
    (k41 : KeyOK T c41 4 1 true M61 C.c41) (k32 : KeyOK T c32 3 2 true M52 C.c32) (k23 : KeyOK T c23 2 3 true (158 * C.c41) C.c23)
    (k14 : KeyOK T c14 1 4 true (158 * C.c32) C.c14) (k05 : KeyOK T c05 0 5 true (158 * C.c23) C.c05) (k30 : KeyOK T c30 3 0 true M50 C.c30)
    (k20 : KeyOK T c20 2 0 true c4 C.c20) (k10 : KeyOK T c10 1 0 true C.c30 C.c10) (k00 : KeyOK T c00 0 0 true C.c20 C.c00) :
    FiveLow ((T.map IntWave.toCoef).map changed) C := by
  have e := derivSum_changed_eq_wsum T fun r hr => (hT r hr).1
  have q41 := key_le hns hT hok (by simp) k41 (by norm_num) (apr_le hT 1 6 M61 (by norm_num) h61)
  have q32 := key_le hns hT hok (by simp) k32 (by norm_num) (apr_le hT 2 5 M52 (by norm_num) h52)
  have q30 := key_le hns hT hok (by simp) k30 (by norm_num) (apr_le hT 0 5 M50 (by norm_num) h50)
  have q23 := key_le hns hT hok (by simp) k23 (by norm_num) fun t => (wsum_le_wsum 158 (gw_two hT 1) 4 t).trans (by linarith [q41 t])
  have q14 := key_le hns hT hok (by simp) k14 (by norm_num) fun t => (wsum_le_wsum 158 (gw_two hT 2) 3 t).trans (by linarith [q32 t])
  have q05 := key_le hns hT hok (by simp) k05 (by norm_num) fun t => (wsum_le_wsum 158 (gw_two hT 3) 2 t).trans (by linarith [q23 t])
  have q20 := key_le hns hT hok (by simp) k20 (by norm_num) fun t => (e 4 0 t).symm.trans_le (h40 t)
  have q10 := key_le hns hT hok (by simp) k10 (by norm_num) q30
  have q00 := key_le hns hT hok (by simp) k00 (by norm_num) q20
  exact ⟨fun t => (e 4 1 t).trans_le (q41 t), fun t => (e 3 2 t).trans_le (q32 t), fun t => (e 2 3 t).trans_le (q23 t), fun t => (e 1 4 t).trans_le (q14 t),
    fun t => (e 0 5 t).trans_le (q05 t), fun t => (e 3 0 t).trans_le (q30 t), fun t => (e 2 0 t).trans_le (q20 t), fun t => (e 1 0 t).trans_le (q10 t),
    fun t => (e 0 0 t).trans_le (q00 t)⟩
end FB_
theorem FiveLow.split {r a b : IntWave} (l l' : List IntWave) (h : FB_.IsSum r a b) {C : StepConst5}
    (hC : FiveLow (((l ++ a :: b :: l').map IntWave.toCoef).map changed) C) : FiveLow (((l ++ r :: l').map IntWave.toCoef).map changed) C := by
  have d := FB_.derivSum_split_changed l l' h
  exact ⟨fun t => (d _ _ t).trans (hC.k41 t), fun t => (d _ _ t).trans (hC.k32 t), fun t => (d _ _ t).trans (hC.k23 t), fun t => (d _ _ t).trans (hC.k14 t),
    fun t => (d _ _ t).trans (hC.k05 t), fun t => (d _ _ t).trans (hC.k30 t), fun t => (d _ _ t).trans (hC.k20 t), fun t => (d _ _ t).trans (hC.k10 t),
    fun t => (d _ _ t).trans (hC.k00 t)⟩
def Scale5 (κ : ℝ) (C₀ C : StepConst5) : Prop :=
  κ * C₀.c41 ≤ C.c41 ∧ κ * C₀.c32 ≤ C.c32 ∧ κ * C₀.c23 ≤ C.c23 ∧ κ * C₀.c14 ≤ C.c14 ∧ κ * C₀.c05 ≤ C.c05 ∧ κ * C₀.c30 ≤ C.c30 ∧
    κ * C₀.c20 ≤ C.c20 ∧ κ * C₀.c10 ≤ C.c10 ∧ κ * C₀.c00 ≤ C.c00
theorem FiveLow.chg {ws : List WaveCoef} {C₀ C : StepConst5} (s : List ℤ) (κ : ℝ) (hκ : 0 ≤ κ) (h : ∀ w ∈ ws, Pos_.Rat s κ w) (hF : FiveLow (ws.map changed) C₀)
    (hC : Scale5 κ C₀ C) : FiveLow (ws.map (chg s)) C := by
  have k := Pos_.derivSum_chg_le s κ h
  have m : ∀ {x y z : ℝ}, x ≤ y → κ * y ≤ z → κ * x ≤ z := fun hxy hz => (mul_le_mul_of_nonneg_left hxy hκ).trans hz
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hC
  exact ⟨fun t => (k _ _ t).trans (m (hF.k41 t) h1), fun t => (k _ _ t).trans (m (hF.k32 t) h2), fun t => (k _ _ t).trans (m (hF.k23 t) h3),
    fun t => (k _ _ t).trans (m (hF.k14 t) h4), fun t => (k _ _ t).trans (m (hF.k05 t) h5), fun t => (k _ _ t).trans (m (hF.k30 t) h6),
    fun t => (k _ _ t).trans (m (hF.k20 t) h7), fun t => (k _ _ t).trans (m (hF.k10 t) h8), fun t => (k _ _ t).trans (m (hF.k00 t) h9)⟩
theorem rat_s24 {ws : List WaveCoef} (hws : ∀ w ∈ ws, w.p.natAbs ≤ 3 ∧ w.q.natAbs ≤ 3 ∧ w.p.natAbs + w.q.natAbs ≤ 5) : ∀ w ∈ ws, Pos_.Rat s24 (1101 / 1000) w :=
  fun w hw => ⟨mul_pos (kb_s24_pos _ (hws w hw).1) (kb_s24_pos _ (hws w hw).2.1),
    mul_pos (kerB_mem ((hws w hw).1.trans (by norm_num))).1 (kerB_mem ((hws w hw).2.1.trans (by norm_num))).1,
    ratio_s24' _ (hws w hw).1 _ (hws w hw).2.1 (hws w hw).2.2⟩
theorem rat_s32 {ws : List WaveCoef} (hws : ∀ w ∈ ws, w.p.natAbs ≤ 3 ∧ w.q.natAbs ≤ 3 ∧ w.p.natAbs + w.q.natAbs ≤ 5) : ∀ w ∈ ws, Pos_.Rat s32 (1039 / 1000) w :=
  fun w hw => ⟨mul_pos (kb_s32_pos _ (hws w hw).1) (kb_s32_pos _ (hws w hw).2.1),
    mul_pos (kerB_mem ((hws w hw).1.trans (by norm_num))).1 (kerB_mem ((hws w hw).2.1.trans (by norm_num))).1,
    ratio_s32' _ (hws w hw).1 _ (hws w hw).2.1 (hws w hw).2.2⟩
end
end E99Hoop.Slim.S04
end

section -- E99Hoop.Slim.S04.Tab24
open scoped EuclideanGeometry
open Real E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S05
namespace E99Hoop.Slim.S04
noncomputable section
theorem deg5_R15 : ∀ w ∈ W15b198.tableR.map IntWave.toCoef, w.p.natAbs ≤ 3 ∧ w.q.natAbs ≤ 3 ∧ w.p.natAbs + w.q.natAbs ≤ 5 := by
  have h : ∀ r ∈ W15b198.tableR, r.p.natAbs ≤ 3 ∧ r.q.natAbs ≤ 3 ∧ r.p.natAbs + r.q.natAbs ≤ 5 := by decide
  intro w hw
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hw
  exact h r hr
theorem deg5_A15 : ∀ w ∈ W15b198.tableA.map IntWave.toCoef, w.p.natAbs ≤ 3 ∧ w.q.natAbs ≤ 3 ∧ w.p.natAbs + w.q.natAbs ≤ 5 := by
  have h : ∀ r ∈ W15b198.tableA, r.p.natAbs ≤ 3 ∧ r.q.natAbs ≤ 3 ∧ r.p.natAbs + r.q.natAbs ≤ 5 := by decide
  intro w hw
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hw
  exact h r hr
def constR15N24 : StepConst where
  a20 := 11.55
  a10 := 0.877
  a11 := 4.893
  a02 := 6.666
  a01 := 1.195
  c40 := 2816.358
  c31 := 988.038
  c22 := 451.19
  c21 := 70.608
  c13 := 263.25
  c12 := 35.563
  c11 := 5.447
  c04 := 366.303
  c03 := 48.808
  c02 := 7.418
  c01 := 1.327
theorem four_R15N24 : FourBounds ((W15b198.tableR.map IntWave.toCoef).map (chg s24)) constR15N24 := by
  refine FourBounds.mono (fourBounds_s24' deg5_R15 (E99Hoop.Sound.StepBounds.four stepBounds_R15)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    norm_num [scaleC, constR15, constR15N24]
def kR15N24 : KConst := ⟨2816358, 988038, 451190, 70608, 263250, 35563, 5447, 366303, 48808, 7418, 1327⟩
theorem kR15N24_is : kR15N24.Is constR15N24 := by constructor <;> norm_num [kR15N24, constR15N24]
def constA15N24 : StepConst where
  a20 := 9.524
  a10 := 0.783
  a11 := 5.048
  a02 := 7.727
  a01 := 1.291
  c40 := 2559.825
  c31 := 1010.278
  c22 := 549.069
  c21 := 72.347
  c13 := 338.338
  c12 := 41.827
  c11 := 5.655
  c04 := 470.678
  c03 := 60.346
  c02 := 8.646
  c01 := 1.44
theorem four_A15N24 : FourBounds ((W15b198.tableA.map IntWave.toCoef).map (chg s24)) constA15N24 := by
  refine FourBounds.mono (fourBounds_s24' deg5_A15 (E99Hoop.Sound.StepBounds.four stepBounds_A15)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    norm_num [scaleC, constA15, constA15N24]
def kA15N24 : KConst := ⟨2559825, 1010278, 549069, 72347, 338338, 41827, 5655, 470678, 60346, 8646, 1440⟩
theorem kA15N24_is : kA15N24.Is constA15N24 := by constructor <;> norm_num [kA15N24, constA15N24]
def constR15N32 : StepConst where
  a20 := 11.55
  a10 := 0.877
  a11 := 4.893
  a02 := 6.666
  a01 := 1.195
  c40 := 2657.762
  c31 := 932.399
  c22 := 425.783
  c21 := 66.632
  c13 := 248.425
  c12 := 33.56
  c11 := 5.14
  c04 := 345.676
  c03 := 46.059
  c02 := 7
  c01 := 1.252
theorem four_R15N32 : FourBounds ((W15b198.tableR.map IntWave.toCoef).map (chg s32)) constR15N32 := by
  refine FourBounds.mono (fourBounds_s32' deg5_R15 (E99Hoop.Sound.StepBounds.four stepBounds_R15)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    norm_num [scaleC, constR15, constR15N32]
def kR15N32 : KConst := ⟨2657762, 932399, 425783, 66632, 248425, 33560, 5140, 345676, 46059, 7000, 1252⟩
theorem kR15N32_is : kR15N32.Is constR15N32 := by constructor <;> norm_num [kR15N32, constR15N32]
def constA15N32 : StepConst where
  a20 := 9.524
  a10 := 0.783
  a11 := 5.048
  a02 := 7.727
  a01 := 1.291
  c40 := 2415.675
  c31 := 953.387
  c22 := 518.15
  c21 := 68.273
  c13 := 319.285
  c12 := 39.472
  c11 := 5.337
  c04 := 444.173
  c03 := 56.948
  c02 := 8.159
  c01 := 1.358
theorem four_A15N32 : FourBounds ((W15b198.tableA.map IntWave.toCoef).map (chg s32)) constA15N32 := by
  refine FourBounds.mono (fourBounds_s32' deg5_A15 (E99Hoop.Sound.StepBounds.four stepBounds_A15)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    norm_num [scaleC, constA15, constA15N32]
def kA15N32 : KConst := ⟨2415675, 953387, 518150, 68273, 319285, 39472, 5337, 444173, 56948, 8159, 1358⟩
theorem kA15N32_is : kA15N32.Is constA15N32 := by constructor <;> norm_num [kA15N32, constA15N32]
end
end E99Hoop.Slim.S04
end

section -- E99Hoop.Slim.S18.ArcB
open Real E99Hoop.Slim.S04
namespace E99Hoop.Slim.S18
noncomputable section
def aqo (R A : ℝ) : ℝ := R * Real.cos A
def aiv (R A : ℝ) : ℝ := (asi R A)⁻¹
theorem aco_pos {R : ℝ} (h0 : 0 < R) (h1 : R < 1) (A : ℝ) : 0 < 1 - aco R A ^ 2 := by
  have h2 : aco R A ^ 2 ≤ R ^ 2 * 1 := by
    rw [aco, mul_pow]
    exact mul_le_mul_of_nonneg_left (Real.sin_sq_le_one A) (sq_nonneg R)
  have h3 : R ^ 2 < 1 := pow_lt_one₀ h0.le h1 two_ne_zero
  linarith
theorem aiv_sq {R : ℝ} (h0 : 0 < R) (h1 : R < 1) (A : ℝ) : aiv R A ^ 2 * (1 - aco R A ^ 2) = 1 := by
  have h := aco_pos h0 h1 A
  rw [aiv, inv_pow, asi, Real.sq_sqrt h.le, inv_mul_cancel₀ h.ne']
theorem aqo_sq (R A : ℝ) : aqo R A ^ 2 + aco R A ^ 2 = R ^ 2 := by
  rw [aqo, aco]
  linear_combination R ^ 2 * Real.sin_sq_add_cos_sq A
theorem hasDerivAt_aco (R A : ℝ) : HasDerivAt (aco R) (aqo R A) A := (Real.hasDerivAt_sin A).const_mul R
theorem hasDerivAt_aqo (R A : ℝ) : HasDerivAt (aqo R) (-aco R A) A := by
  refine ((Real.hasDerivAt_cos A).const_mul R).congr_deriv ?_
  rw [aco]
  ring
theorem hasDerivAt_asi {R : ℝ} (h0 : 0 < R) (h1 : R < 1) (A : ℝ) : HasDerivAt (asi R) (-(2 * (aco R A * aqo R A)) / (2 * asi R A)) A := by
  have d1 : HasDerivAt (fun x : ℝ => 1 - aco R x ^ 2) (-(2 * (aco R A * aqo R A))) A := by
    rw [show (fun x : ℝ => 1 - aco R x ^ 2) = fun x : ℝ => 1 - aco R x * aco R x from funext fun x => by ring]
    refine (((hasDerivAt_aco R A).mul (hasDerivAt_aco R A)).const_sub 1).congr_deriv ?_
    ring
  exact d1.sqrt (aco_pos h0 h1 A).ne'
theorem hasDerivAt_aiv {R : ℝ} (h0 : 0 < R) (h1 : R < 1) (A : ℝ) :
    HasDerivAt (aiv R) (aco R A * aqo R A * (aiv R A * aiv R A * aiv R A)) A := by
  refine ((hasDerivAt_asi h0 h1 A).inv (Real.sqrt_pos.2 (aco_pos h0 h1 A)).ne').congr_deriv ?_
  rw [aiv]
  ring
theorem arcStmt : ArcStmt := by
  intro R h0 h1
  have hc := hasDerivAt_aco R
  have hq := hasDerivAt_aqo R
  have hi := hasDerivAt_aiv h0 h1
  have k1 := aiv_sq h0 h1
  have k2 := aqo_sq R
  have e1 : arc1 R = fun A : ℝ => -(aqo R A * aiv R A) := funext fun A => by rw [arc1, arh, aqo, aiv, div_eq_mul_inv]
  have e2 : arc2 R = fun A : ℝ => (1 - R ^ 2) * (aco R A * (aiv R A * aiv R A * aiv R A)) := funext fun A => by
    rw [arc2, aiv]
    ring
  have e3 : arc3 R = fun A : ℝ => (1 - R ^ 2) * (aqo R A * (aiv R A * aiv R A * aiv R A * aiv R A * aiv R A) * (1 + 2 * (aco R A * aco R A))) :=
    funext fun A => by
      rw [arc3, arh, aqo, aiv]
      ring
  have e4 : arc4 R = fun A : ℝ => (1 - R ^ 2) * (4 * aco R A * (aqo R A * aiv R A) ^ 2 * (2 + aco R A ^ 2) * aiv R A ^ 5 -
      (1 - R ^ 2) * aco R A * (1 + 2 * aco R A ^ 2) * aiv R A ^ 7) := funext fun A => by
    rw [arc4, arh, aqo, aiv]
    ring
  refine ⟨fun A => ?_, fun A => ?_, fun A => ?_, fun A => ?_⟩
  · have h := aco_pos h0 h1 A
    have n1 : aco R A ≠ -1 := fun hh => by
      rw [hh] at h
      norm_num at h
    have n2 : aco R A ≠ 1 := fun hh => by
      rw [hh] at h
      norm_num at h
    refine ((Real.hasDerivAt_arccos n1 n2).comp A (hc A)).congr_deriv ?_
    rw [arc1, arh, ← asi, aqo]
    ring
  · rw [e1, e2]
    refine (((hq A).mul (hi A)).neg).congr_deriv ?_
    linear_combination (-(aco R A * aiv R A)) * k1 A - aco R A * aiv R A ^ 3 * k2 A
  · rw [e2, e3]
    refine (((hc A).mul (((hi A).mul (hi A)).mul (hi A))).const_mul (1 - R ^ 2)).congr_deriv ?_
    simp only [Pi.mul_apply]
    linear_combination (-((1 - R ^ 2) * aqo R A * aiv R A ^ 3)) * k1 A
  · rw [e3, e4]
    refine ((((hq A).mul ((((hi A).mul (hi A)).mul (hi A)).mul (hi A) |>.mul (hi A))).mul
      ((((hc A).mul (hc A)).const_mul 2).const_add 1)).const_mul (1 - R ^ 2)).congr_deriv ?_
    simp only [Pi.mul_apply]
    linear_combination ((1 - R ^ 2) * aco R A * ((1 + 2 * aco R A ^ 2) * aiv R A ^ 5 - 4 * aqo R A ^ 2 * aiv R A ^ 5)) * k1 A +
      (1 - R ^ 2) * aco R A * (1 + 2 * aco R A ^ 2) * aiv R A ^ 7 * k2 A
end
end E99Hoop.Slim.S18
end

section -- E99Hoop.Slim.S18.Lev2Stmt
open scoped EuclideanGeometry
open Real E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04
namespace E99Hoop.Slim.S18
noncomputable section
structure ChainOn (p q : ℝ) (F F1 F2 F3 F4 : ℝ → ℝ) : Prop where
  d1 : ∀ s : ℝ, p ≤ s → s ≤ q → HasDerivAt F (F1 s) s
  d2 : ∀ s : ℝ, p ≤ s → s ≤ q → HasDerivAt F1 (F2 s) s
  d3 : ∀ s : ℝ, p ≤ s → s ≤ q → HasDerivAt F2 (F3 s) s
  d4 : ∀ s : ℝ, p ≤ s → s ≤ q → HasDerivAt F3 (F4 s) s
def OnFour (f : ℝ → ℝ) (p q M : ℝ) : Prop := ∃ F : ℝ → ℝ, (∀ s : ℝ, p ≤ s → s ≤ q → F s = f s) ∧ LocalFour F p q M
def ExtendStmt : Prop := ∀ (p q : ℝ) (F F1 F2 F3 F4 : ℝ → ℝ), p ≤ q → ChainOn p q F F1 F2 F3 F4 →
  ∃ G G1 G2 G3 G4 : ℝ → ℝ, TurnH.Chain4 G G1 G2 G3 G4 ∧
    ∀ s : ℝ, p ≤ s → s ≤ q → G s = F s ∧ G1 s = F1 s ∧ G2 s = F2 s ∧ G3 s = F3 s ∧ G4 s = F4 s
def sB (c : ℕ → ℝ) : ℝ := √(1 - c 0 ^ 2)
def aB (c : ℕ → ℝ) : ℕ → ℝ
  | 1 => -(c 1 / sB c)
  | 2 => |c 2| / sB c + |c 0| * c 1 ^ 2 / sB c ^ 3
  | 3 => |c 3| / sB c + 3 * |c 0 * c 1 * c 2| / sB c ^ 3 + |c 1| ^ 3 * (1 + 2 * c 0 ^ 2) / sB c ^ 5
  | 4 => |c 4| / sB c + |c 0| * (4 * |c 1 * c 3| + 3 * c 2 ^ 2) / sB c ^ 3 + 6 * c 1 ^ 2 * |c 2| * (1 + 2 * c 0 ^ 2) / sB c ^ 5 +
      |c 0| * c 1 ^ 4 * (9 + 6 * c 0 ^ 2) / sB c ^ 7
  | _ => 0
def ArcPathStmt : Prop := ∀ (p q : ℝ) (c : ℝ → ℕ → ℝ),
  ChainOn p q (fun a : ℝ => c a 0) (fun a : ℝ => c a 1) (fun a : ℝ => c a 2) (fun a : ℝ => c a 3) (fun a : ℝ => c a 4) →
  (∀ a : ℝ, p ≤ a → a ≤ q → |c a 0| < 1) →
  ∃ B2 B3 B4 : ℝ → ℝ, ChainOn p q (fun a : ℝ => Real.arccos (c a 0)) (fun a : ℝ => aB (c a) 1) B2 B3 B4 ∧
    ∀ a : ℝ, p ≤ a → a ≤ q → |B2 a| ≤ aB (c a) 2 ∧ |B3 a| ≤ aB (c a) 3 ∧ |B4 a| ≤ aB (c a) 4
def kt (a : ℝ) : ℝ := Real.cos a / Real.sin a
def kD (a : ℝ) : ℕ → ℝ
  | 0 => kt a
  | 1 => -(1 + kt a ^ 2)
  | 2 => 2 * kt a * (1 + kt a ^ 2)
  | 3 => -(2 * (1 + kt a ^ 2) * (1 + 3 * kt a ^ 2))
  | 4 => 8 * kt a * (1 + kt a ^ 2) * (2 + 3 * kt a ^ 2)
  | _ => 0
def rD (a : ℝ) : ℕ → ℝ
  | 0 => circR a
  | 1 => -(circR a * kt a)
  | 2 => circR a * (1 + 2 * kt a ^ 2)
  | 3 => -(circR a * kt a * (5 + 6 * kt a ^ 2))
  | 4 => circR a * (5 + 28 * kt a ^ 2 + 24 * kt a ^ 4)
  | _ => 0
def cS (b a : ℝ) : ℕ → ℝ
  | 0 => (Real.cos b + kD a 0 * Real.sin b) / 2
  | j + 1 => kD a (j + 1) * Real.sin b / 2
def mS (b a : ℝ) : ℕ → ℝ
  | 0 => (kD a 0 * Real.cos b - Real.sin b) / 2
  | j + 1 => kD a (j + 1) * Real.cos b / 2
def cF (s a : ℝ) : ℕ → ℝ
  | 0 => (Real.cos (a + s) + kD a 0 * Real.sin (a + s)) / 2
  | 1 => (-Real.sin (a + s) + kD a 1 * Real.sin (a + s) + kD a 0 * Real.cos (a + s)) / 2
  | 2 => (-Real.cos (a + s) + kD a 2 * Real.sin (a + s) + 2 * kD a 1 * Real.cos (a + s) - kD a 0 * Real.sin (a + s)) / 2
  | 3 => (Real.sin (a + s) + kD a 3 * Real.sin (a + s) + 3 * kD a 2 * Real.cos (a + s) - 3 * kD a 1 * Real.sin (a + s) - kD a 0 * Real.cos (a + s)) / 2
  | 4 => (Real.cos (a + s) + kD a 4 * Real.sin (a + s) + 4 * kD a 3 * Real.cos (a + s) - 6 * kD a 2 * Real.sin (a + s) - 4 * kD a 1 * Real.cos (a + s) +
      kD a 0 * Real.sin (a + s)) / 2
  | _ => 0
def mF (s a : ℝ) : ℕ → ℝ
  | 0 => (kD a 0 * Real.cos (a + s) - Real.sin (a + s)) / 2
  | 1 => (-Real.cos (a + s) + kD a 1 * Real.cos (a + s) - kD a 0 * Real.sin (a + s)) / 2
  | 2 => (Real.sin (a + s) + kD a 2 * Real.cos (a + s) - 2 * kD a 1 * Real.sin (a + s) - kD a 0 * Real.cos (a + s)) / 2
  | 3 => (Real.cos (a + s) + kD a 3 * Real.cos (a + s) - 3 * kD a 2 * Real.sin (a + s) - 3 * kD a 1 * Real.cos (a + s) + kD a 0 * Real.sin (a + s)) / 2
  | 4 => (-Real.sin (a + s) + kD a 4 * Real.cos (a + s) - 4 * kD a 3 * Real.sin (a + s) - 6 * kD a 2 * Real.cos (a + s) + 4 * kD a 1 * Real.sin (a + s) +
      kD a 0 * Real.cos (a + s)) / 2
  | _ => 0
def IsCh (p q : ℝ) (f : ℝ → ℕ → ℝ) : Prop :=
  ChainOn p q (fun a : ℝ => f a 0) (fun a : ℝ => f a 1) (fun a : ℝ => f a 2) (fun a : ℝ => f a 3) (fun a : ℝ => f a 4)
def LevelChainsStmt : Prop :=
  (∀ p q : ℝ, (∀ a : ℝ, p ≤ a → a ≤ q → 0 < Real.sin a) →
    IsCh p q rD ∧ (∀ b : ℝ, IsCh p q (cS b) ∧ IsCh p q (mS b)) ∧ ∀ s : ℝ, IsCh p q (cF s) ∧ IsCh p q (mF s)) ∧
  ∀ a : ℝ, 0 < Real.sin a → (∀ b : ℝ, circR a * Real.sin (a + b) = cS b a 0 ∧ circR a * Real.cos (a + b) = mS b a 0) ∧
    ∀ s : ℝ, circR a * Real.sin (2 * a + s) = cF s a 0 ∧ circR a * Real.cos (2 * a + s) = mF s a 0
def prod4 (c m : ℕ → ℝ) : ℝ := |c 4 * m 0| + 4 * |c 3 * m 1| + 6 * |c 2 * m 2| + 4 * |c 1 * m 3| + |c 0 * m 4|
def sp1 (r P x : ℝ) : ℝ := √(4 * r ^ 2 + P ^ 2 - 4 * r * P * x)
def sp2 (r P Q x y z : ℝ) : ℝ := √(4 * r ^ 2 + 4 * P ^ 2 + Q ^ 2 - 8 * r * P * x - 4 * r * Q * y + 4 * P * Q * z)
def levS (C : StepConst) (a b : ℝ) : ℝ :=
  let r : ℕ → ℝ := rD a
  let x : ℕ → ℝ := aB (cS b a)
  let P : ℝ := 1 + x 1
  let Q : ℝ := 1 - x 1
  let B : ℝ := Real.arccos (cS b a 0)
  (quart C |P| (x 2) (x 3) (x 4) (sp1 (r 1) P (Real.cos (a + b + B))) (2 * |r 2| + ej2 |P| (x 2)) (2 * |r 3| + ej3 |P| (x 2) (x 3))
        (2 * |r 4| + ej4 |P| (x 2) (x 3) (x 4)) +
      quart C |Q| (x 2) (x 3) (x 4) (sp1 (r 1) Q (Real.cos (a + b - B))) (2 * |r 2| + ej2 |Q| (x 2)) (2 * |r 3| + ej3 |Q| (x 2) (x 3))
        (2 * |r 4| + ej4 |Q| (x 2) (x 3) (x 4)) +
      quart C |Q| (x 2) (x 3) (x 4) (sp2 (r 1) P Q (Real.cos (a + b + B)) (Real.cos (a + b - B)) (Real.cos (2 * B)))
        (2 * |r 2| + 2 * ej2 |P| (x 2) + ej2 |Q| (x 2)) (2 * |r 3| + 2 * ej3 |P| (x 2) (x 3) + ej3 |Q| (x 2) (x 3))
        (2 * |r 4| + 2 * ej4 |P| (x 2) (x 3) (x 4) + ej4 |Q| (x 2) (x 3) (x 4)) +
      quart C |P| (x 2) (x 3) (x 4) (sp2 (r 1) Q P (Real.cos (a + b - B)) (Real.cos (a + b + B)) (Real.cos (2 * B)))
        (2 * |r 2| + 2 * ej2 |Q| (x 2) + ej2 |P| (x 2)) (2 * |r 3| + 2 * ej3 |Q| (x 2) (x 3) + ej3 |P| (x 2) (x 3))
        (2 * |r 4| + 2 * ej4 |Q| (x 2) (x 3) (x 4) + ej4 |P| (x 2) (x 3) (x 4))) / 2 +
    prod4 (cS b a) (mS b a)
def levF (C : StepConst) (a s : ℝ) : ℝ :=
  let m : ℕ → ℝ := mF s a
  let x : ℕ → ℝ := aB (cF s a)
  quart C |x 1| (x 2) (x 3) (x 4) (√(4 * m 1 ^ 2 + x 1 ^ 2 + 4 * m 1 * x 1 * cF s a 0)) (2 * |m 2| + ej2 |x 1| (x 2)) (2 * |m 3| + ej3 |x 1| (x 2) (x 3))
      (2 * |m 4| + ej4 |x 1| (x 2) (x 3) (x 4)) +
    quart C |x 1| (x 2) (x 3) (x 4) (√(4 * m 1 ^ 2 + x 1 ^ 2 - 4 * m 1 * x 1 * cF s a 0)) (2 * |m 2| + ej2 |x 1| (x 2)) (2 * |m 3| + ej3 |x 1| (x 2) (x 3))
      (2 * |m 4| + ej4 |x 1| (x 2) (x 3) (x 4)) +
    prod4 (cF s a) (mF s a)
def LevShortStmt : Prop := ∀ (ws : List WaveCoef) (C : StepConst), FourBounds ws C → (∀ w ∈ ws, 2 / √3 ≤ ‖w.k‖) → ∀ (O : R2d) (t b p q M : ℝ),
  π / 6 < p → p ≤ q → q ≤ π / 2 → (∀ a : ℝ, p ≤ a → a ≤ q → levS C a b ≤ M) →
    OnFour (fun a : ℝ => Gs ws O (circR a) t (t + 2 * a + 2 * b)) p q M ∧ OnFour (fun a : ℝ => Gs ws O (circR a) (t - 2 * a - 2 * b) t) p q M
def LevFarStmt : Prop := ∀ (ws : List WaveCoef) (C : StepConst), FourBounds ws C → (∀ w ∈ ws, 2 / √3 ≤ ‖w.k‖) → ∀ (O : R2d) (t b₁ b₂ p q M : ℝ),
  π / 6 < p → p ≤ q → q ≤ π / 2 → (∀ a : ℝ, p ≤ a → a ≤ q → levF C a (b₁ + b₂) ≤ M) →
    OnFour (fun a : ℝ => Gs ws O (circR a) (t + 2 * a + 2 * b₂) (t - 2 * a - 2 * b₁ + 2 * π)) p q M
def LevelFourStmt : Prop := ∀ (ws : List WaveCoef) (C : StepConst), FourBounds ws C → (∀ w ∈ ws, 2 / √3 ≤ ‖w.k‖) → ∀ (O : R2d) (t b₁ b₂ p q M₁ M₂ M₃ : ℝ),
  π / 6 < p → p ≤ q → q ≤ π / 2 → (∀ a : ℝ, p ≤ a → a ≤ q → levS C a b₂ ≤ M₁ ∧ levF C a (b₁ + b₂) ≤ M₂ ∧ levS C a b₁ ≤ M₃) →
    OnFour (fun a : ℝ => fL ws O a t (2 * b₁) (2 * b₂)) p q (M₁ + M₂ + M₃)
def Cell3Stmt : Prop :=
  ∀ (ws : List WaveCoef) (C : StepConst), FourBounds ws C → ∀ (α₀ w : ℝ) (O : R2d) (ω₀ m M₁ M₃ Ma : ℝ) (n g : ℕ) (ra rx ry : List Row)
    (p'' q'' Ka νa p q Kx νx p' q' Ky νy : ℝ) (la ha lx hx ly hy : ℤ), 0 < n → Rule ra p'' q'' Ka νa la ha → Rule rx p q Kx νx lx hx → Rule ry p' q' Ky νy ly hy →
    0 ≤ Ka → 0 ≤ νa → 0 ≤ Kx → 0 ≤ νx → 0 ≤ Ky → 0 ≤ M₁ → 0 ≤ M₃ → 0 ≤ Ma →
    let d : ℝ := 2 * ang g
    (∀ i : ℤ, la ≤ i → i ≤ ha →
      SideFour ws O (circR (α₀ + w * (i : ℝ))) (2 * (α₀ + w * (i : ℝ)) + d * min (lx : ℝ) (ly : ℝ)) (2 * (α₀ + w * (i : ℝ)) + d * max (hx : ℝ) (hy : ℝ)) M₁ ∧
      SideFour ws O (circR (α₀ + w * (i : ℝ))) (2 * π - 4 * (α₀ + w * (i : ℝ)) - d * ((hx : ℝ) + (hy : ℝ)))
        (2 * π - 4 * (α₀ + w * (i : ℝ)) - d * ((lx : ℝ) + (ly : ℝ))) M₃) →
    (∀ t x y : ℝ, p ≤ x → x ≤ q → p' ≤ y → y ≤ q' → OnFour (fun z : ℝ => fL ws O (α₀ + w * z) t (d * x) (d * y)) (la : ℝ) (ha : ℝ) (w ^ 4 * Ma)) →
    (∀ τ ∈ ra, ∀ ρ ∈ rx, ∀ σ ∈ ry, ∀ t : ℤ, (τ.app fun i : ℤ => testVal ws O (α₀ + w * (i : ℝ)) ω₀ n g ρ σ t) ≤ -m) →
    ∀ t z x y : ℝ, p'' ≤ z → z ≤ q'' → p ≤ x → x ≤ q → p' ≤ y → y ≤ q' →
      AngleShape (α₀ + w * z) (α₀ + w * z + d * x / 2) (α₀ + w * z + d * y / 2) (π - (α₀ + w * z + d * x / 2) - (α₀ + w * z + d * y / 2)) →
      fL ws O (α₀ + w * z) t (d * x) (d * y) ≤
        -m + (35 / 1152 * (2 * π / (n : ℝ)) ^ 4 * C.d4tot (circR (α₀ + w * z)) + 5 / 3 * (Ka * (w ^ 4 * Ma) + νa * ((Kx + νx * Ky) * d ^ 4 * (M₁ + M₃))))
end
end E99Hoop.Slim.S18
end

section -- E99Hoop.Slim.S18.Quart
open scoped EuclideanGeometry
open Real E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04
namespace E99Hoop.Slim.S18
noncomputable section
theorem chain4_mul {U U1 U2 U3 U4 G G1 G2 G3 G4 : ℝ → ℂ} (hU : TurnH.Chain4 U U1 U2 U3 U4) (hG : TurnH.Chain4 G G1 G2 G3 G4) :
    TurnH.Chain4 (fun s : ℝ => U s * G s) (fun s : ℝ => U1 s * G s + U s * G1 s) (fun s : ℝ => U2 s * G s + 2 * (U1 s * G1 s) + U s * G2 s)
      (fun s : ℝ => U3 s * G s + 3 * (U2 s * G1 s) + 3 * (U1 s * G2 s) + U s * G3 s)
      (fun s : ℝ => U4 s * G s + 4 * (U3 s * G1 s) + 6 * (U2 s * G2 s) + 4 * (U1 s * G3 s) + U s * G4 s) := by
  refine ⟨fun s => (hU.d1 s).mul (hG.d1 s), fun s => ?_, fun s => ?_, fun s => ?_⟩
  · refine (((hU.d2 s).mul (hG.d1 s)).add ((hU.d1 s).mul (hG.d2 s))).congr_deriv ?_
    ring
  · refine ((((hU.d3 s).mul (hG.d1 s)).add (((hU.d2 s).mul (hG.d2 s)).const_mul 2)).add ((hU.d1 s).mul (hG.d3 s))).congr_deriv ?_
    ring
  · refine (((((hU.d4 s).mul (hG.d1 s)).add (((hU.d3 s).mul (hG.d2 s)).const_mul 3)).add (((hU.d2 s).mul (hG.d3 s)).const_mul 3)).add
      ((hU.d1 s).mul (hG.d4 s))).congr_deriv ?_
    ring
theorem chain4_comp {f : ℕ → ℝ → ℂ} (hf : ∀ (j : ℕ) (t : ℝ), HasDerivAt (f j) (f (j + 1) t) t) {β β1 β2 β3 β4 : ℝ → ℝ}
    (hβ : TurnH.Chain4 β β1 β2 β3 β4) :
    TurnH.Chain4 (fun s : ℝ => f 0 (β s)) (fun s : ℝ => (β1 s : ℂ) * f 1 (β s))
      (fun s : ℝ => (β1 s : ℂ) * (β1 s : ℂ) * f 2 (β s) + (β2 s : ℂ) * f 1 (β s))
      (fun s : ℝ => (β1 s : ℂ) * (β1 s : ℂ) * (β1 s : ℂ) * f 3 (β s) + 3 * ((β1 s : ℂ) * (β2 s : ℂ) * f 2 (β s)) + (β3 s : ℂ) * f 1 (β s))
      (fun s : ℝ => (β1 s : ℂ) * (β1 s : ℂ) * (β1 s : ℂ) * (β1 s : ℂ) * f 4 (β s) + 6 * ((β1 s : ℂ) * (β1 s : ℂ) * (β2 s : ℂ) * f 3 (β s)) +
        (3 * ((β2 s : ℂ) * (β2 s : ℂ)) + 4 * ((β1 s : ℂ) * (β3 s : ℂ))) * f 2 (β s) + (β4 s : ℂ) * f 1 (β s)) := by
  have key : ∀ (j : ℕ) (s : ℝ), HasDerivAt (fun x : ℝ => f j (β x)) ((β1 s : ℂ) * f (j + 1) (β s)) s := fun j s =>
    ((hf j (β s)).scomp s (hβ.d1 s)).congr_deriv Complex.real_smul
  have v0 : ∀ s : ℝ, HasDerivAt (fun x : ℝ => f 0 (β x)) ((β1 s : ℂ) * f 1 (β s)) s := key 0
  have v1 : ∀ s : ℝ, HasDerivAt (fun x : ℝ => f 1 (β x)) ((β1 s : ℂ) * f 2 (β s)) s := key 1
  have v2 : ∀ s : ℝ, HasDerivAt (fun x : ℝ => f 2 (β x)) ((β1 s : ℂ) * f 3 (β s)) s := key 2
  have v3 : ∀ s : ℝ, HasDerivAt (fun x : ℝ => f 3 (β x)) ((β1 s : ℂ) * f 4 (β s)) s := key 3
  have b1 : ∀ s : ℝ, HasDerivAt (fun x : ℝ => (β1 x : ℂ)) (β2 s : ℂ) s := fun s => (hβ.d2 s).ofReal_comp
  have b2 : ∀ s : ℝ, HasDerivAt (fun x : ℝ => (β2 x : ℂ)) (β3 s : ℂ) s := fun s => (hβ.d3 s).ofReal_comp
  have b3 : ∀ s : ℝ, HasDerivAt (fun x : ℝ => (β3 x : ℂ)) (β4 s : ℂ) s := fun s => (hβ.d4 s).ofReal_comp
  refine ⟨v0, fun s => ?_, fun s => ?_, fun s => ?_⟩
  · refine ((b1 s).mul (v1 s)).congr_deriv ?_
    ring
  · refine ((((b1 s).mul (b1 s)).mul (v2 s)).add ((b2 s).mul (v1 s))).congr_deriv ?_
    simp only [Pi.mul_apply]
    ring
  · refine (((((b1 s).mul (b1 s)).mul (b1 s)).mul (v3 s)).add ((((b1 s).mul (b2 s)).mul (v2 s)).const_mul 3) |>.add ((b3 s).mul (v1 s))).congr_deriv ?_
    simp only [Pi.mul_apply]
    ring
theorem chain4_E (w : WaveCoef) {y y1 y2 y3 y4 : ℝ → R2d} (hy : TurnH.Chain4 y y1 y2 y3 y4) :
    TurnH.Chain4 (fun s : ℝ => w.E (y s)) (fun s : ℝ => w.E (y s) * TurnH.D w.k (y1 s))
      (fun s : ℝ => w.E (y s) * (TurnH.D w.k (y1 s) * TurnH.D w.k (y1 s) + TurnH.D w.k (y2 s)))
      (fun s : ℝ => w.E (y s) * (TurnH.D w.k (y1 s) * TurnH.D w.k (y1 s) * TurnH.D w.k (y1 s) +
        3 * (TurnH.D w.k (y1 s) * TurnH.D w.k (y2 s)) + TurnH.D w.k (y3 s)))
      (fun s : ℝ => w.E (y s) * (TurnH.D w.k (y1 s) * TurnH.D w.k (y1 s) * TurnH.D w.k (y1 s) * TurnH.D w.k (y1 s) +
        6 * (TurnH.D w.k (y1 s) * TurnH.D w.k (y1 s) * TurnH.D w.k (y2 s)) + 3 * (TurnH.D w.k (y2 s) * TurnH.D w.k (y2 s)) +
        4 * (TurnH.D w.k (y1 s) * TurnH.D w.k (y3 s)) + TurnH.D w.k (y4 s))) := by
  have g : ∀ s : ℝ, HasDerivAt (fun x : ℝ => w.E (y x)) (w.E (y s) * TurnH.D w.k (y1 s)) s := fun s => (TurnH.hasDerivAt_D w.k (hy.d1 s)).cexp
  have a1 : ∀ s : ℝ, HasDerivAt (fun x : ℝ => TurnH.D w.k (y1 x)) (TurnH.D w.k (y2 s)) s := fun s => TurnH.hasDerivAt_D w.k (hy.d2 s)
  have a2 : ∀ s : ℝ, HasDerivAt (fun x : ℝ => TurnH.D w.k (y2 x)) (TurnH.D w.k (y3 s)) s := fun s => TurnH.hasDerivAt_D w.k (hy.d3 s)
  have a3 : ∀ s : ℝ, HasDerivAt (fun x : ℝ => TurnH.D w.k (y3 x)) (TurnH.D w.k (y4 s)) s := fun s => TurnH.hasDerivAt_D w.k (hy.d4 s)
  refine ⟨g, fun s => ?_, fun s => ?_, fun s => ?_⟩
  · refine ((g s).mul (a1 s)).congr_deriv ?_
    ring
  · refine ((g s).mul (((a1 s).mul (a1 s)).add (a2 s))).congr_deriv ?_
    simp only [Pi.mul_apply, Pi.add_apply]
    ring
  · refine ((g s).mul ((((a1 s).mul (a1 s)).mul (a1 s)).add (((a1 s).mul (a2 s)).const_mul 3) |>.add (a3 s))).congr_deriv ?_
    simp only [Pi.mul_apply, Pi.add_apply]
    ring
theorem chain4_re {F F1 F2 F3 F4 : ℝ → ℂ} (h : TurnH.Chain4 F F1 F2 F3 F4) :
    TurnH.Chain4 (fun s : ℝ => (F s).re) (fun s : ℝ => (F1 s).re) (fun s : ℝ => (F2 s).re) (fun s : ℝ => (F3 s).re) (fun s : ℝ => (F4 s).re) :=
  ⟨fun s => hasDerivAt_re (h.d1 s), fun s => hasDerivAt_re (h.d2 s), fun s => hasDerivAt_re (h.d3 s), fun s => hasDerivAt_re (h.d4 s)⟩
theorem norm_four {g v0 v1 v2 v3 v4 b1 b2 b3 b4 a1 a2 a3 a4 : ℂ} {T1 T2 T3 T4 X1 X2 X3 X4 : ℝ} (hg : ‖g‖ ≤ 1) (h1 : ‖b1‖ ≤ T1) (h2 : ‖b2‖ ≤ T2)
    (h3 : ‖b3‖ ≤ T3) (h4 : ‖b4‖ ≤ T4) (k1 : ‖a1‖ ≤ X1) (k2 : ‖a2‖ ≤ X2) (k3 : ‖a3‖ ≤ X3) (k4 : ‖a4‖ ≤ X4) :
    ‖(b1 * b1 * b1 * b1 * v4 + 6 * (b1 * b1 * b2 * v3) + (3 * (b2 * b2) + 4 * (b1 * b3)) * v2 + b4 * v1) * g +
        4 * ((b1 * b1 * b1 * v3 + 3 * (b1 * b2 * v2) + b3 * v1) * (g * a1)) + 6 * ((b1 * b1 * v2 + b2 * v1) * (g * (a1 * a1 + a2))) +
        4 * (b1 * v1 * (g * (a1 * a1 * a1 + 3 * (a1 * a2) + a3))) +
        v0 * (g * (a1 * a1 * a1 * a1 + 6 * (a1 * a1 * a2) + 3 * (a2 * a2) + 4 * (a1 * a3) + a4))‖ ≤
      (T1 * T1 * T1 * T1 * ‖v4‖ + 6 * (T1 * T1 * T2 * ‖v3‖) + (3 * (T2 * T2) + 4 * (T1 * T3)) * ‖v2‖ + T4 * ‖v1‖) * 1 +
        4 * ((T1 * T1 * T1 * ‖v3‖ + 3 * (T1 * T2 * ‖v2‖) + T3 * ‖v1‖) * (1 * X1)) + 6 * ((T1 * T1 * ‖v2‖ + T2 * ‖v1‖) * (1 * (X1 * X1 + X2))) +
        4 * (T1 * ‖v1‖ * (1 * (X1 * X1 * X1 + 3 * (X1 * X2) + X3))) +
        ‖v0‖ * (1 * (X1 * X1 * X1 * X1 + 6 * (X1 * X1 * X2) + 3 * (X2 * X2) + 4 * (X1 * X3) + X4)) := by
  have mm : ∀ {x y : ℂ} {p q : ℝ}, ‖x‖ ≤ p → ‖y‖ ≤ q → ‖x * y‖ ≤ p * q := fun hx hy => by
    rw [norm_mul]
    exact mul_le_mul hx hy (norm_nonneg _) ((norm_nonneg _).trans hx)
  have pp : ∀ {x y : ℂ} {p q : ℝ}, ‖x‖ ≤ p → ‖y‖ ≤ q → ‖x + y‖ ≤ p + q := fun hx hy => (norm_add_le _ _).trans (add_le_add hx hy)
  have n3 : ‖(3 : ℂ)‖ ≤ 3 := by simp
  have n4 : ‖(4 : ℂ)‖ ≤ 4 := by simp
  have n6 : ‖(6 : ℂ)‖ ≤ 6 := by simp
  have r : ∀ x : ℂ, ‖x‖ ≤ ‖x‖ := fun _ => le_rfl
  refine pp (pp (pp (pp (mm ?_ hg) (mm n4 (mm ?_ (mm hg k1)))) (mm n6 (mm ?_ (mm hg ?_)))) (mm n4 (mm (mm h1 (r v1)) (mm hg ?_)))) (mm (r v0) (mm hg ?_))
  · exact pp (pp (pp (mm (mm (mm (mm h1 h1) h1) h1) (r v4)) (mm n6 (mm (mm (mm h1 h1) h2) (r v3))))
      (mm (pp (mm n3 (mm h2 h2)) (mm n4 (mm h1 h3))) (r v2))) (mm h4 (r v1))
  · exact pp (pp (mm (mm (mm h1 h1) h1) (r v3)) (mm n3 (mm (mm h1 h2) (r v2)))) (mm h3 (r v1))
  · exact pp (mm (mm h1 h1) (r v2)) (mm h2 (r v1))
  · exact pp (mm k1 k1) k2
  · exact pp (pp (mm (mm k1 k1) k1) (mm n3 (mm k1 k2))) k3
  · exact pp (pp (pp (pp (mm (mm (mm k1 k1) k1) k1) (mm n6 (mm (mm k1 k1) k2))) (mm n3 (mm k2 k2))) (mm n4 (mm k1 k3))) k4
def qS (N : ℕ → ℕ → ℝ) (T1 T2 T3 T4 Z1 Z2 Z3 Z4 : ℝ) : ℝ :=
  N 4 0 * T1 ^ 4 + 6 * N 3 0 * T1 ^ 2 * T2 + N 2 0 * (3 * T2 ^ 2 + 4 * T1 * T3) + N 1 0 * T4 +
    4 * Z1 * (N 3 1 * T1 ^ 3 + 3 * N 2 1 * T1 * T2 + N 1 1 * T3) +
    6 * (T1 ^ 2 * (N 2 2 * Z1 ^ 2 + N 2 1 * Z2) + T2 * (N 1 2 * Z1 ^ 2 + N 1 1 * Z2)) +
    4 * T1 * (N 1 3 * Z1 ^ 3 + 3 * N 1 2 * Z1 * Z2 + N 1 1 * Z3) +
    (N 0 4 * Z1 ^ 4 + 6 * N 0 3 * Z1 ^ 2 * Z2 + N 0 2 * (3 * Z2 ^ 2 + 4 * Z1 * Z3) + N 0 1 * Z4)
theorem wave_quart (w : WaveCoef) {β β1 β2 β3 β4 : ℝ → ℝ} {y y1 y2 y3 y4 : ℝ → R2d} (hβ : TurnH.Chain4 β β1 β2 β3 β4) (hy : TurnH.Chain4 y y1 y2 y3 y4) :
    ∃ F1 F2 F3 F4 : ℝ → ℝ, TurnH.Chain4 (fun s : ℝ => (w.W (e (β s)) * w.E (y s)).re) F1 F2 F3 F4 ∧
      ∀ s T1 T2 T3 T4 Z1 Z2 Z3 Z4 : ℝ, |β1 s| ≤ T1 → |β2 s| ≤ T2 → |β3 s| ≤ T3 → |β4 s| ≤ T4 → 2 * ‖y1 s‖ ≤ Z1 → 2 * ‖y2 s‖ ≤ Z2 →
        2 * ‖y3 s‖ ≤ Z3 → 2 * ‖y4 s‖ ≤ Z4 →
        |F4 s| ≤ qS (fun j i : ℕ => (π * ‖w.k‖) ^ i * ‖iteratedDeriv j (wt w) (β s)‖) T1 T2 T3 T4 Z1 Z2 Z3 Z4 := by
  have hW := chain4_comp (f := fun j : ℕ => iteratedDeriv j (wt w)) (hasDerivAt_wt w) hβ
  refine ⟨_, _, _, _, (chain4_re (chain4_mul hW (chain4_E w hy))).congr fun s => ?_, fun s T1 T2 T3 T4 Z1 Z2 Z3 Z4 h1 h2 h3 h4 k1 k2 k3 k4 => ?_⟩
  · rw [iteratedDeriv_zero]
    rfl
  · have hK : 0 ≤ π * ‖w.k‖ := mul_nonneg Real.pi_pos.le (norm_nonneg _)
    have c : ∀ {x T : ℝ}, |x| ≤ T → ‖(x : ℂ)‖ ≤ T := fun h => by rwa [Complex.norm_real, Real.norm_eq_abs]
    have a : ∀ {v : R2d} {Z : ℝ}, 2 * ‖v‖ ≤ Z → ‖TurnH.D w.k v‖ ≤ π * ‖w.k‖ * Z := fun {v Z} h => by
      refine (TurnH.norm_D_le _ _).trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h hK))
      ring
    refine (Complex.abs_re_le_norm _).trans ((norm_four (w.norm_E _).le (c h1) (c h2) (c h3) (c h4) (a k1) (a k2) (a k3) (a k4)).trans (le_of_eq ?_))
    simp only [qS]
    ring
theorem step_quart (ws : List WaveCoef) {β β1 β2 β3 β4 : ℝ → ℝ} {y y1 y2 y3 y4 : ℝ → R2d} (hβ : TurnH.Chain4 β β1 β2 β3 β4)
    (hy : TurnH.Chain4 y y1 y2 y3 y4) :
    ∃ F1 F2 F3 F4 : ℝ → ℝ, TurnH.Chain4 (fun s : ℝ => stepU ws (β s) (y s)) F1 F2 F3 F4 ∧
      ∀ s T1 T2 T3 T4 Z1 Z2 Z3 Z4 : ℝ, |β1 s| ≤ T1 → |β2 s| ≤ T2 → |β3 s| ≤ T3 → |β4 s| ≤ T4 → 2 * ‖y1 s‖ ≤ Z1 → 2 * ‖y2 s‖ ≤ Z2 →
        2 * ‖y3 s‖ ≤ Z3 → 2 * ‖y4 s‖ ≤ Z4 → |F4 s| ≤ qS (fun j i : ℕ => derivSum ws j i (β s)) T1 T2 T3 T4 Z1 Z2 Z3 Z4 := by
  induction ws with
  | nil =>
    refine ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, ⟨fun s => ?_, fun s => hasDerivAt_const s 0, fun s => hasDerivAt_const s 0,
      fun s => hasDerivAt_const s 0⟩, fun s T1 T2 T3 T4 Z1 Z2 Z3 Z4 _ _ _ _ _ _ _ _ => by simp [qS, derivSum]⟩
    simpa [stepU] using hasDerivAt_const s (0 : ℝ)
  | cons w ws ih =>
    obtain ⟨F1, F2, F3, F4, hF, hb⟩ := ih
    obtain ⟨G1, G2, G3, G4, hG, hg⟩ := wave_quart w hβ hy
    refine ⟨_, _, _, _, by simpa only [stepU, List.map_cons, List.sum_cons] using hG.add hF, fun s T1 T2 T3 T4 Z1 Z2 Z3 Z4 h1 h2 h3 h4 k1 k2 k3 k4 => ?_⟩
    refine (abs_add_le _ _).trans ((add_le_add (hg s _ _ _ _ _ _ _ _ h1 h2 h3 h4 k1 k2 k3 k4) (hb s _ _ _ _ _ _ _ _ h1 h2 h3 h4 k1 k2 k3 k4)).trans
      (le_of_eq ?_))
    simp only [qS, derivSum_eq, List.map_cons, List.sum_cons]
    ring
theorem iw_nonneg : 0 ≤ iw := div_nonneg (Real.sqrt_nonneg _) (mul_nonneg zero_le_two Real.pi_pos.le)
theorem derivSum_iw {ws : List WaveCoef} (hk : ∀ w ∈ ws, 2 / √3 ≤ ‖w.k‖) (j : ℕ) (t : ℝ) : derivSum ws j 0 t ≤ iw * derivSum ws j 1 t := by
  have hpi := Real.pi_pos
  have h3 : (0 : ℝ) < √3 := Real.sqrt_pos.2 (by norm_num)
  have h2 : iw * (π * (2 / √3)) = 1 := by
    calc iw * (π * (2 / √3)) = √3 / √3 * (π / π) := by
          rw [iw]
          ring
      _ = 1 := by rw [div_self h3.ne', div_self hpi.ne', mul_one]
  rw [derivSum_eq, derivSum_eq, ← List.sum_map_mul_left]
  refine List.sum_le_sum fun w hw => ?_
  have h1 : 1 ≤ iw * (π * ‖w.k‖) := by
    rw [← h2]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hk w hw) hpi.le) iw_nonneg
  rw [pow_zero, one_mul, pow_one, ← mul_assoc]
  exact le_mul_of_one_le_left (norm_nonneg _) h1
theorem quartStmt : QuartStmt := by
  intro ws C hF hk β β1 β2 β3 β4 y y1 y2 y3 y4 hβ hy
  obtain ⟨F1, F2, F3, F4, hc, hb⟩ := step_quart ws hβ hy
  refine ⟨F1, F2, F3, F4, hc, fun s T1 T2 T3 T4 Z1 Z2 Z3 Z4 h1 h2 h3 h4 k1 k2 k3 k4 => (hb s _ _ _ _ _ _ _ _ h1 h2 h3 h4 k1 k2 k3 k4).trans ?_⟩
  have t1 : 0 ≤ T1 := (abs_nonneg _).trans h1
  have t2 : 0 ≤ T2 := (abs_nonneg _).trans h2
  have t3 : 0 ≤ T3 := (abs_nonneg _).trans h3
  have t4 : 0 ≤ T4 := (abs_nonneg _).trans h4
  have z1 : 0 ≤ Z1 := (mul_nonneg zero_le_two (norm_nonneg _)).trans k1
  have z2 : 0 ≤ Z2 := (mul_nonneg zero_le_two (norm_nonneg _)).trans k2
  have z3 : 0 ≤ Z3 := (mul_nonneg zero_le_two (norm_nonneg _)).trans k3
  have z4 : 0 ≤ Z4 := (mul_nonneg zero_le_two (norm_nonneg _)).trans k4
  have c30 : derivSum ws 3 0 (β s) ≤ iw * C.c31 := (derivSum_iw hk 3 _).trans (mul_le_mul_of_nonneg_left (hF.k31 _) iw_nonneg)
  have c20 : derivSum ws 2 0 (β s) ≤ iw * C.c21 := (derivSum_iw hk 2 _).trans (mul_le_mul_of_nonneg_left (hF.k21 _) iw_nonneg)
  have c10 : derivSum ws 1 0 (β s) ≤ iw * C.c11 := (derivSum_iw hk 1 _).trans (mul_le_mul_of_nonneg_left (hF.k11 _) iw_nonneg)
  have c40 := hF.k40 (β s)
  have c31 := hF.k31 (β s)
  have c22 := hF.k22 (β s)
  have c21 := hF.k21 (β s)
  have c13 := hF.k13 (β s)
  have c12 := hF.k12 (β s)
  have c11 := hF.k11 (β s)
  have c04 := hF.k04 (β s)
  have c03 := hF.k03 (β s)
  have c02 := hF.k02 (β s)
  have c01 := hF.k01 (β s)
  simp only [qS, quart]
  gcongr
end
end E99Hoop.Slim.S18
end

section -- E99Hoop.Slim.S18.SideFour
open scoped EuclideanGeometry
open Real E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04
namespace E99Hoop.Slim.S18
noncomputable section
theorem hd_comb {a b β : ℝ → ℝ} {a' b' β' s : ℝ} (ha : HasDerivAt a a' s) (hb : HasDerivAt b b' s) (hβ : HasDerivAt β β' s) :
    HasDerivAt (fun x : ℝ => a x • J (e (β x)) - b x • e (β x)) ((a' - b s * β') • J (e (β s)) - (b' + a s * β') • e (β s)) s := by
  have h1 := (hasDerivAt_e (β s)).scomp s hβ
  have h2 := (hasDerivAt_J_e (β s)).scomp s hβ
  refine ((ha.smul h2).sub (hb.smul h1)).congr_deriv ?_
  simp only [Function.comp_apply]
  module
theorem n_comb (a b θ : ℝ) {x y : ℝ} (ha : |a| ≤ x) (hb : |b| ≤ y) : ‖a • J (e θ) - b • e θ‖ ≤ x + y := by
  refine (norm_sub_le _ _).trans ?_
  rw [norm_Je_mul, norm_e_mul]
  exact add_le_add ha hb
theorem ej_bounds (θ x1 x2 x3 x4 v b2 b3 b4 : ℝ) (h1 : |x1| ≤ v) (h2 : |x2| ≤ b2) (h3 : |x3| ≤ b3) (h4 : |x4| ≤ b4) :
    ‖x1 • J (e θ)‖ ≤ ej1 v ∧ ‖x2 • J (e θ) - (x1 ^ 2) • e θ‖ ≤ ej2 v b2 ∧
      ‖(x3 - x1 ^ 3) • J (e θ) - (3 * x1 * x2) • e θ‖ ≤ ej3 v b2 b3 ∧
      ‖(x4 - 6 * x1 ^ 2 * x2) • J (e θ) - (3 * x2 ^ 2 + 4 * x1 * x3 - x1 ^ 4) • e θ‖ ≤ ej4 v b2 b3 b4 := by
  have hv : 0 ≤ v := (abs_nonneg _).trans h1
  have p : ∀ n : ℕ, |x1 ^ n| ≤ v ^ n := fun n => by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 n
  have p2 := p 2
  have p3 := abs_le.1 (p 3)
  have p4 := abs_le.1 (p 4)
  have q2 : |x2 ^ 2| ≤ b2 ^ 2 := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) h2 2
  have p12 : |x1 * x2| ≤ v * b2 := by
    rw [abs_mul]
    exact mul_le_mul h1 h2 (abs_nonneg _) hv
  have p112 : |x1 ^ 2 * x2| ≤ v ^ 2 * b2 := by
    rw [abs_mul]
    exact mul_le_mul p2 h2 (abs_nonneg _) (by positivity)
  have p13 : |x1 * x3| ≤ v * b3 := by
    rw [abs_mul]
    exact mul_le_mul h1 h3 (abs_nonneg _) hv
  have k3 := abs_le.1 h3
  have k4 := abs_le.1 h4
  have m2 := abs_le.1 q2
  have m12 := abs_le.1 p12
  have m112 := abs_le.1 p112
  have m13 := abs_le.1 p13
  refine ⟨(norm_Je_mul _ _).le.trans h1, (n_comb _ _ θ h2 p2).trans (le_of_eq ?_), ?_, ?_⟩
  · rw [ej2]
    ring
  · refine (n_comb _ _ θ (x := b3 + v ^ 3) (y := 3 * (v * b2)) (abs_le.2 ⟨?_, ?_⟩) (abs_le.2 ⟨?_, ?_⟩)).trans (le_of_eq ?_)
    · linarith only [k3.1, p3.2]
    · linarith only [k3.2, p3.1]
    · linarith only [m12.1]
    · linarith only [m12.2]
    · rw [ej3]
      ring
  · refine (n_comb _ _ θ (x := b4 + 6 * (v ^ 2 * b2)) (y := 3 * b2 ^ 2 + 4 * (v * b3) + v ^ 4) (abs_le.2 ⟨?_, ?_⟩)
      (abs_le.2 ⟨?_, ?_⟩)).trans (le_of_eq ?_)
    · linarith only [k4.1, m112.2]
    · linarith only [k4.2, m112.1]
    · linarith only [m2.1, m13.1, p4.2]
    · linarith only [m2.2, m13.2, p4.1]
    · rw [ej4]
      ring
theorem ePath : EPathStmt := by
  intro β β1 β2 β3 β4 h
  have hsq : ∀ s : ℝ, HasDerivAt (fun x : ℝ => β1 x ^ 2) (2 * β1 s * β2 s) s := fun s => ((h.d2 s).pow 2).congr_deriv (by norm_num)
  have hcu : ∀ s : ℝ, HasDerivAt (fun x : ℝ => β1 x ^ 3) (3 * β1 s ^ 2 * β2 s) s := fun s => ((h.d2 s).pow 3).congr_deriv (by norm_num)
  have h3 : ∀ s : ℝ, HasDerivAt (fun x : ℝ => β3 x - β1 x ^ 3) (β4 s - 3 * β1 s ^ 2 * β2 s) s := fun s => (h.d4 s).sub (hcu s)
  have h12 : ∀ s : ℝ, HasDerivAt (fun x : ℝ => 3 * β1 x * β2 x) (3 * β2 s * β2 s + 3 * β1 s * β3 s) s :=
    fun s => ((h.d2 s).const_mul 3).mul (h.d3 s)
  refine ⟨fun s => β1 s • J (e (β s)), fun s => β2 s • J (e (β s)) - (β1 s ^ 2) • e (β s),
    fun s => (β3 s - β1 s ^ 3) • J (e (β s)) - (3 * β1 s * β2 s) • e (β s),
    fun s => (β4 s - 6 * β1 s ^ 2 * β2 s) • J (e (β s)) - (3 * β2 s ^ 2 + 4 * β1 s * β3 s - β1 s ^ 4) • e (β s),
    ⟨fun s => ?_, fun s => ?_, fun s => ?_, fun s => ?_⟩, fun s v b2 b3 b4 k1 k2 k3 k4 => ej_bounds _ _ _ _ _ _ _ _ _ k1 k2 k3 k4⟩
  · exact (hasDerivAt_e (β s)).scomp s (h.d1 s)
  · refine ((h.d2 s).smul ((hasDerivAt_J_e (β s)).scomp s (h.d1 s))).congr_deriv ?_
    simp only [Function.comp_apply]
    module
  · refine (hd_comb (h.d3 s) (hsq s) (h.d1 s)).congr_deriv ?_
    module
  · refine (hd_comb (h3 s) (h12 s) (h.d1 s)).congr_deriv ?_
    module
theorem chain_smul {F F1 F2 F3 F4 : ℝ → R2d} (h : TurnH.Chain4 F F1 F2 F3 F4) (c : ℝ) : TurnH.Chain4 (fun s : ℝ => c • F s)
    (fun s : ℝ => c • F1 s) (fun s : ℝ => c • F2 s) (fun s : ℝ => c • F3 s) (fun s : ℝ => c • F4 s) :=
  ⟨fun s => (h.d1 s).const_smul c, fun s => (h.d2 s).const_smul c, fun s => (h.d3 s).const_smul c, fun s => (h.d4 s).const_smul c⟩
theorem chain_from {F F1 F2 F3 F4 : ℝ → R2d} (h : TurnH.Chain4 F F1 F2 F3 F4) (X : R2d) (c : ℝ) : TurnH.Chain4 (fun s : ℝ => X + c • F s)
    (fun s : ℝ => c • F1 s) (fun s : ℝ => c • F2 s) (fun s : ℝ => c • F3 s) (fun s : ℝ => c • F4 s) :=
  ⟨fun s => ((h.d1 s).const_smul c).const_add X, fun s => (h.d2 s).const_smul c, fun s => (h.d3 s).const_smul c,
    fun s => (h.d4 s).const_smul c⟩
theorem n_one {σ : ℝ} (hσ : |σ| = 1) {v : R2d} {a : ℝ} (h : ‖v‖ ≤ a) : 2 * ‖σ • ((1 / 2 : ℝ) • v)‖ ≤ a := by
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hσ, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  linarith only [h]
theorem n_two {σ : ℝ} (hσ : |σ| = 1) {u v : R2d} {a b : ℝ} (hu : ‖u‖ ≤ b) (hv : ‖v‖ ≤ a) : 2 * ‖σ • (u + (1 / 2 : ℝ) • v)‖ ≤ 2 * b + a := by
  have h := norm_add_le u ((1 / 2 : ℝ) • v)
  rw [norm_smul (1 / 2 : ℝ) v, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h
  rw [norm_smul, Real.norm_eq_abs, hσ]
  linarith only [h, hu, hv]
def fourSt (ws : List WaveCoef) (X : R2d) (σ p q : ℝ) : ℝ :=
  (stepU ws p (X + σ • ((1 / 2 : ℝ) • e p)) + stepU ws q (X + σ • ((1 / 2 : ℝ) • e q)) +
    stepU ws p (X + σ • (e q + (1 / 2 : ℝ) • e p)) + stepU ws q (X + σ • (e p + (1 / 2 : ℝ) • e q))) / 2
theorem side_end {ws : List WaveCoef} {C : StepConst} (hQ : QuartStmt) (hF : FourBounds ws C) (hk : ∀ w ∈ ws, 2 / √3 ≤ ‖w.k‖) (X : R2d) (σ : ℝ)
    (hσ : |σ| = 1) {p p1 p2 p3 p4 q q1 q2 q3 q4 : ℝ → ℝ} (hp : TurnH.Chain4 p p1 p2 p3 p4) (hq : TurnH.Chain4 q q1 q2 q3 q4) :
    ∃ F1 F2 F3 F4 : ℝ → ℝ, TurnH.Chain4 (fun s : ℝ => fourSt ws X σ (p s) (q s)) F1 F2 F3 F4 ∧ ∀ s v w b2 b3 b4 : ℝ, |p1 s| ≤ v → |q1 s| ≤ w →
      |p2 s| ≤ b2 → |q2 s| ≤ b2 → |p3 s| ≤ b3 → |q3 s| ≤ b3 → |p4 s| ≤ b4 → |q4 s| ≤ b4 → |F4 s| ≤ sideQ C v w b2 b3 b4 := by
  obtain ⟨P1, P2, P3, P4, hP, bP⟩ := ePath p p1 p2 p3 p4 hp
  obtain ⟨Q1, Q2, Q3, Q4, hQ', bQ⟩ := ePath q q1 q2 q3 q4 hq
  obtain ⟨a1, a2, a3, a4, ha, ba⟩ := hQ ws C hF hk _ _ _ _ _ _ _ _ _ _ hp (chain_from (chain_smul hP (1 / 2)) X σ)
  obtain ⟨b1, b2, b3, b4, hb, bb⟩ := hQ ws C hF hk _ _ _ _ _ _ _ _ _ _ hq (chain_from (chain_smul hQ' (1 / 2)) X σ)
  obtain ⟨c1, c2, c3, c4, hc, bc⟩ := hQ ws C hF hk _ _ _ _ _ _ _ _ _ _ hp (chain_from (hQ'.add (chain_smul hP (1 / 2))) X σ)
  obtain ⟨d1, d2, d3, d4, hd, bd⟩ := hQ ws C hF hk _ _ _ _ _ _ _ _ _ _ hq (chain_from (hP.add (chain_smul hQ' (1 / 2))) X σ)
  refine ⟨_, _, _, _, ((((ha.add hb).add hc).add hd).const_mul (1 / 2)).congr fun s => ?_, fun s v w k2 k3 k4 u1 v1 u2 v2 u3 v3 u4 v4 => ?_⟩
  · rw [fourSt]
    ring
  · obtain ⟨x1, x2, x3, x4⟩ := bP s v k2 k3 k4 u1 u2 u3 u4
    obtain ⟨y1, y2, y3, y4⟩ := bQ s w k2 k3 k4 v1 v2 v3 v4
    have r1 := abs_le.1 (ba s v k2 k3 k4 _ _ _ _ u1 u2 u3 u4 (n_one hσ x1) (n_one hσ x2) (n_one hσ x3) (n_one hσ x4))
    have r2 := abs_le.1 (bb s w k2 k3 k4 _ _ _ _ v1 v2 v3 v4 (n_one hσ y1) (n_one hσ y2) (n_one hσ y3) (n_one hσ y4))
    have r3 := abs_le.1 (bc s v k2 k3 k4 _ _ _ _ u1 u2 u3 u4 (n_two hσ y1 x1) (n_two hσ y2 x2) (n_two hσ y3 x3) (n_two hσ y4 x4))
    have r4 := abs_le.1 (bd s w k2 k3 k4 _ _ _ _ v1 v2 v3 v4 (n_two hσ x1 y1) (n_two hσ x2 y2) (n_two hσ x3 y3) (n_two hσ x4 y4))
    rw [sideQ]
    refine abs_le.2 ⟨?_, ?_⟩
    · linarith only [r1.1, r2.1, r3.1, r4.1]
    · linarith only [r1.2, r2.2, r3.2, r4.2]
theorem sideQ_symm (C : StepConst) (v w b2 b3 b4 : ℝ) : sideQ C v w b2 b3 b4 = sideQ C w v b2 b3 b4 := by
  rw [sideQ, sideQ]
  ring
theorem side_arc {ws : List WaveCoef} {C : StepConst} (hQ : QuartStmt) (hF : FourBounds ws C) (hk : ∀ w ∈ ws, 2 / √3 ≤ ‖w.k‖) (X : R2d) (σ : ℝ)
    (hσ : |σ| = 1) (c₀ κ : ℝ) {B B1 B2 B3 B4 : ℝ → ℝ} (hB : TurnH.Chain4 B B1 B2 B3 B4) :
    ∃ F1 F2 F3 F4 : ℝ → ℝ, TurnH.Chain4 (fun A : ℝ => fourSt ws X σ (c₀ + κ * A + B A) (c₀ + κ * A - B A)) F1 F2 F3 F4 ∧
      ∀ A v w b2 b3 b4 : ℝ, |κ + B1 A| ≤ v → |κ - B1 A| ≤ w → |B2 A| ≤ b2 → |B3 A| ≤ b3 → |B4 A| ≤ b4 → |F4 A| ≤ sideQ C v w b2 b3 b4 := by
  have hp : TurnH.Chain4 (fun A : ℝ => c₀ + κ * A + B A) (fun A : ℝ => κ + B1 A) B2 B3 B4 :=
    ⟨fun s => (TurnH.hasDerivAt_lin c₀ κ s).add (hB.d1 s), fun s => (hB.d2 s).const_add κ, hB.d3, hB.d4⟩
  have hq : TurnH.Chain4 (fun A : ℝ => c₀ + κ * A - B A) (fun A : ℝ => κ - B1 A) (fun A : ℝ => -B2 A) (fun A : ℝ => -B3 A) (fun A : ℝ => -B4 A) :=
    ⟨fun s => (TurnH.hasDerivAt_lin c₀ κ s).sub (hB.d1 s), fun s => (hB.d2 s).const_sub κ, fun s => (hB.d3 s).neg, fun s => (hB.d4 s).neg⟩
  obtain ⟨F1, F2, F3, F4, h, b⟩ := side_end hQ hF hk X σ hσ hp hq
  exact ⟨F1, F2, F3, F4, h, fun A v w b2 b3 b4 k1 k1' k2 k3 k4 =>
    b A v w b2 b3 b4 k1 k1' k2 ((abs_neg _).le.trans k2) k3 ((abs_neg _).le.trans k3) k4 ((abs_neg _).le.trans k4)⟩
theorem mid_left (O : R2d) {R A B : ℝ} (ψ : ℝ) (hc : Real.cos B = R * Real.sin A) : O + (R * Real.cos A) • e ψ =
    O + R • e (ψ - A) + (1 / 2 : ℝ) • (e (ψ + π / 2 + B) + e (ψ + π / 2 - B)) := by
  apply ext2
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e_zero_coord, Real.cos_sub, Real.cos_add, Real.sin_add, Real.cos_pi_div_two,
      Real.sin_pi_div_two]
    linear_combination Real.sin ψ * hc
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e_one_coord, Real.sin_sub, Real.cos_add, Real.sin_add, Real.cos_pi_div_two,
      Real.sin_pi_div_two]
    linear_combination -Real.cos ψ * hc
theorem mid_right (O : R2d) {R A B : ℝ} (ψ : ℝ) (hc : Real.cos B = R * Real.sin A) : O + (R * Real.cos A) • e ψ =
    O + R • e (ψ + A) - (1 / 2 : ℝ) • (e (ψ + π / 2 + B) + e (ψ + π / 2 - B)) := by
  apply ext2
  · simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, e_zero_coord, Real.cos_sub, Real.cos_add, Real.sin_add,
      Real.cos_pi_div_two, Real.sin_pi_div_two]
    linear_combination -Real.sin ψ * hc
  · simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, e_one_coord, Real.sin_sub, Real.cos_add, Real.sin_add,
      Real.cos_pi_div_two, Real.sin_pi_div_two]
    linear_combination Real.cos ψ * hc
theorem sideVal_left (ws : List WaveCoef) {m X : R2d} {t B : ℝ} (h : m = X + (1 / 2 : ℝ) • (e (t + B) + e (t - B))) :
    sideVal ws m t B = fourSt ws X 1 (t + B) (t - B) := by
  have h1 : m - (1 / 2 : ℝ) • e (t - B) = X + (1 : ℝ) • ((1 / 2 : ℝ) • e (t + B)) := by rw [h]; module
  have h2 : m + (1 / 2 : ℝ) • e (t - B) = X + (1 : ℝ) • (e (t - B) + (1 / 2 : ℝ) • e (t + B)) := by rw [h]; module
  have h3 : m - (1 / 2 : ℝ) • e (t + B) = X + (1 : ℝ) • ((1 / 2 : ℝ) • e (t - B)) := by rw [h]; module
  have h4 : m + (1 / 2 : ℝ) • e (t + B) = X + (1 : ℝ) • (e (t + B) + (1 / 2 : ℝ) • e (t - B)) := by rw [h]; module
  rw [sideVal, fourSt, h1, h2, h3, h4]
  ring
theorem sideVal_right (ws : List WaveCoef) {m X : R2d} {t B : ℝ} (h : m = X - (1 / 2 : ℝ) • (e (t + B) + e (t - B))) :
    sideVal ws m t B = fourSt ws X (-1) (t + B) (t - B) := by
  have h1 : m - (1 / 2 : ℝ) • e (t - B) = X + (-1 : ℝ) • (e (t - B) + (1 / 2 : ℝ) • e (t + B)) := by rw [h]; module
  have h2 : m + (1 / 2 : ℝ) • e (t - B) = X + (-1 : ℝ) • ((1 / 2 : ℝ) • e (t + B)) := by rw [h]; module
  have h3 : m - (1 / 2 : ℝ) • e (t + B) = X + (-1 : ℝ) • (e (t + B) + (1 / 2 : ℝ) • e (t - B)) := by rw [h]; module
  have h4 : m + (1 / 2 : ℝ) • e (t + B) = X + (-1 : ℝ) • ((1 / 2 : ℝ) • e (t - B)) := by rw [h]; module
  rw [sideVal, fourSt, h1, h2, h3, h4]
  ring
theorem cos_Bs {R : ℝ} (hR : 0 < R) (hR1 : R ≤ 1) (A : ℝ) : Real.cos (Bs R A) = R * Real.sin A := by
  rw [Bs]
  split_ifs with h
  · have h1 : |R * Real.sin A| ≤ 1 := by
      rw [abs_mul, abs_of_pos hR]
      exact mul_le_one₀ hR1 (abs_nonneg _) (Real.abs_sin_le_one A)
    exact Real.cos_arccos (abs_le.1 h1).1 (abs_le.1 h1).2
  · rw [Real.cos_pi_div_two_sub, le_antisymm hR1 (not_lt.1 h), one_mul]
theorem gs_left (ws : List WaveCoef) (O : R2d) {R : ℝ} (hR : 0 < R) (hR1 : R ≤ 1) (u v A : ℝ) (hA : A = (v - u) / 2) : Gs ws O R u v =
    fourSt ws (O + R • e u) 1 (u + π / 2 + 1 * A + Bs R A) (u + π / 2 + 1 * A - Bs R A) - R ^ 2 / 2 * Real.sin (v - u) + √3 / 12 := by
  have hm := mid_left O (u + A) (cos_Bs hR hR1 A)
  rw [add_sub_cancel_right u A] at hm
  rw [Gs, ← hA, show (u + v) / 2 = u + A by rw [hA]; ring, sideVal_left ws hm, show u + A + π / 2 = u + π / 2 + 1 * A by ring]
theorem gs_right (ws : List WaveCoef) (O : R2d) {R : ℝ} (hR : 0 < R) (hR1 : R ≤ 1) (u v A : ℝ) (hA : A = (v - u) / 2) : Gs ws O R u v =
    fourSt ws (O + R • e v) (-1) (v + π / 2 + -1 * A + Bs R A) (v + π / 2 + -1 * A - Bs R A) - R ^ 2 / 2 * Real.sin (v - u) + √3 / 12 := by
  have hm := mid_right O (v - A) (cos_Bs hR hR1 A)
  rw [sub_add_cancel v A] at hm
  rw [Gs, ← hA, show (u + v) / 2 = v - A by rw [hA]; ring, sideVal_right ws hm, show v - A + π / 2 = v + π / 2 + -1 * A by ring]
theorem chain_sin : TurnH.Chain4 (fun s : ℝ => Real.sin s) (fun s : ℝ => Real.cos s) (fun s : ℝ => -Real.sin s) (fun s : ℝ => -Real.cos s)
    (fun s : ℝ => Real.sin s) :=
  ⟨Real.hasDerivAt_sin, Real.hasDerivAt_cos, fun s => (Real.hasDerivAt_sin s).neg, fun s => (Real.hasDerivAt_cos s).neg.congr_deriv (neg_neg _)⟩
theorem finish {S S1 S2 S3 S4 G : ℝ → ℝ} (hS : TurnH.Chain4 S S1 S2 S3 S4) (R k a₀ c₁ b₀ τ : ℝ) (hc : c₁ ^ 4 = 1 / 16) (hτ : τ ^ 4 = 1)
    (hG : ∀ s : ℝ, G s = S (a₀ + c₁ * s) - R ^ 2 / 2 * Real.sin (b₀ + τ * s) + k) :
    ∃ F1 F2 F3 F4 : ℝ → ℝ, TurnH.Chain4 G F1 F2 F3 F4 ∧ ∀ s N : ℝ, |S4 (a₀ + c₁ * s)| ≤ N → |F4 s| ≤ N / 16 + R ^ 2 / 2 := by
  have h1 := hS.comp_lin a₀ c₁
  have h2 := (chain_sin.comp_lin b₀ τ).const_mul (-(R ^ 2 / 2))
  have h3 : TurnH.Chain4 (fun _ : ℝ => k) (fun _ : ℝ => 0) (fun _ : ℝ => 0) (fun _ : ℝ => 0) (fun _ : ℝ => 0) :=
    ⟨fun s => hasDerivAt_const s _, fun s => hasDerivAt_const s _, fun s => hasDerivAt_const s _, fun s => hasDerivAt_const s _⟩
  refine ⟨_, _, _, _, ((h1.add h2).add h3).congr fun s => ?_, fun s N hN => ?_⟩
  · show G s = S (a₀ + c₁ * s) + -(R ^ 2 / 2) * Real.sin (b₀ + τ * s) + k
    rw [hG s]
    ring
  · show |c₁ ^ 4 * S4 (a₀ + c₁ * s) + -(R ^ 2 / 2) * (τ ^ 4 * Real.sin (b₀ + τ * s)) + 0| ≤ N / 16 + R ^ 2 / 2
    have h5 : 0 ≤ R ^ 2 / 2 := by positivity
    have h6 : |R ^ 2 / 2 * Real.sin (b₀ + τ * s)| ≤ R ^ 2 / 2 := by
      rw [abs_mul, abs_of_nonneg h5]
      exact mul_le_of_le_one_right h5 (Real.abs_sin_le_one _)
    have h7 := abs_le.1 h6
    have h8 := abs_le.1 hN
    rw [hc, hτ]
    refine abs_le.2 ⟨?_, ?_⟩
    · linarith only [h7.2, h8.1]
    · linarith only [h7.1, h8.2]
theorem arcB (hA : ArcStmt) {C : StepConst} {R A₀ A₁ M : ℝ} (hR : 0 < R) (hR1 : R ≤ 1) (hM : SideLe C R A₀ A₁ M) :
    ∃ B1 B2 B3 B4 : ℝ → ℝ, TurnH.Chain4 (Bs R) B1 B2 B3 B4 ∧ ∀ A : ℝ, A₀ ≤ A → A ≤ A₁ → ∃ v w b2 b3 b4 : ℝ, |1 + B1 A| ≤ v ∧ |1 - B1 A| ≤ w ∧
      |B2 A| ≤ b2 ∧ |B3 A| ≤ b3 ∧ |B4 A| ≤ b4 ∧ sideQ C v w b2 b3 b4 / 16 + R ^ 2 / 2 ≤ M := by
  rw [SideLe] at hM
  by_cases h : R < 1
  · rw [if_pos h] at hM
    have e1 : Bs R = fun A : ℝ => Real.arccos (R * Real.sin A) := funext fun A => if_pos h
    rw [e1]
    refine ⟨arc1 R, arc2 R, arc3 R, arc4 R, hA R hR h, fun A h0 h1 => ⟨|1 - arh R A|, |1 + arh R A|, (1 - R ^ 2) * |aco R A| / asi R A ^ 3,
      (1 - R ^ 2) * |arh R A| * (1 + 2 * aco R A ^ 2) / asi R A ^ 4, |arc4 R A|, ?_, ?_, ?_, ?_, le_rfl, hM A h0 h1⟩⟩
    all_goals
      have hk : 0 ≤ 1 - R ^ 2 := by nlinarith only [hR, h]
      have hs : 0 ≤ asi R A := Real.sqrt_nonneg _
      have hp : 0 ≤ 1 + 2 * aco R A ^ 2 := by positivity
      refine le_of_eq ?_
    · rw [arc1, ← sub_eq_add_neg]
    · rw [arc1, sub_neg_eq_add]
    · rw [arc2, abs_div, abs_mul, abs_of_nonneg hk, abs_of_nonneg (pow_nonneg hs 3)]
    · rw [arc3, abs_div, abs_mul, abs_mul, abs_of_nonneg hk, abs_of_nonneg hp, abs_of_nonneg (pow_nonneg hs 4)]
  · rw [if_neg h] at hM
    have e1 : Bs R = fun A : ℝ => π / 2 - A := funext fun A => if_neg h
    have e2 : R = 1 := le_antisymm hR1 (not_lt.1 h)
    rw [e1]
    refine ⟨fun _ => -1, fun _ => 0, fun _ => 0, fun _ => 0, ⟨fun s => (hasDerivAt_id' s).const_sub (π / 2), fun s => hasDerivAt_const s _,
      fun s => hasDerivAt_const s _, fun s => hasDerivAt_const s _⟩, fun A _ _ => ⟨0, 2, 0, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, ?_⟩⟩
    rw [e2, one_pow]
    exact hM
theorem sideFour (hQ : QuartStmt) (hA : ArcStmt) : SideFourStmt := by
  intro ws C hF hk O R A₀ A₁ M hR hR1 hM
  obtain ⟨B1, B2, B3, B4, hB, hb⟩ := arcB hA hR hR1 hM
  refine ⟨fun u => ?_, fun v => ?_⟩
  · obtain ⟨S1, S2, S3, S4, hS, bS⟩ := side_arc hQ hF hk (O + R • e u) 1 abs_one (u + π / 2) 1 hB
    obtain ⟨F1, F2, F3, F4, hF', bF⟩ := finish (G := fun v : ℝ => Gs ws O R u v) hS R (√3 / 12) (-u / 2) (1 / 2) (-u) 1 (by norm_num) (by norm_num)
      fun v => (gs_left ws O hR hR1 u v (-u / 2 + 1 / 2 * v) (by ring)).trans (by rw [show v - u = -u + 1 * v by ring])
    refine ⟨F1, F2, F3, F4, hF', fun s h1 h2 => ?_⟩
    obtain ⟨v, w, b2, b3, b4, k1, k1', k2, k3, k4, kM⟩ := hb (-u / 2 + 1 / 2 * s) (by linarith only [h1]) (by linarith only [h2])
    exact (bF s _ (bS _ v w b2 b3 b4 k1 k1' k2 k3 k4)).trans kM
  · obtain ⟨S1, S2, S3, S4, hS, bS⟩ := side_arc hQ hF hk (O + R • e v) (-1) (by norm_num) (v + π / 2) (-1) hB
    obtain ⟨F1, F2, F3, F4, hF', bF⟩ := finish (G := fun u : ℝ => Gs ws O R u v) hS R (√3 / 12) (v / 2) (-1 / 2) v (-1) (by norm_num) (by norm_num)
      fun u => (gs_right ws O hR hR1 u v (v / 2 + -1 / 2 * u) (by ring)).trans (by rw [show v - u = v + -1 * u by ring])
    refine ⟨F1, F2, F3, F4, hF', fun s h1 h2 => ?_⟩
    obtain ⟨x, w, b2, b3, b4, k1, k1', k2, k3, k4, kM⟩ := hb (v / 2 + -1 / 2 * s) (by linarith only [h2]) (by linarith only [h1])
    have j1 : |-1 + B1 (v / 2 + -1 / 2 * s)| ≤ w := by
      rw [← abs_neg]
      refine le_trans (le_of_eq (congrArg abs ?_)) k1'
      ring
    have j2 : |-1 - B1 (v / 2 + -1 / 2 * s)| ≤ x := by
      rw [← abs_neg]
      refine le_trans (le_of_eq (congrArg abs ?_)) k1
      ring
    rw [sideQ_symm] at kM
    exact (bF s _ (bS _ w x b2 b3 b4 j1 j2 k2 k3 k4)).trans kM
end
end E99Hoop.Slim.S18
end

section -- E99Hoop.Interfaces.Prices
open scoped EuclideanGeometry Topology
open Real
namespace E99Hoop
noncomputable section
open Classical in
def exIn (𝒯 : Finset (Finset R2d)) (U : Set R2d) : ℝ := ∑ T ∈ 𝒯 with centroid T ∈ U, exF T
def slab (z₀ : R2d) (φ l a c : ℝ) : Set R2d :=
  {z | |(inner ℝ (z - z₀) (e φ) : ℝ)| ≤ l ∧ a ≤ (inner ℝ (z - z₀) (e (φ + π / 2)) : ℝ) ∧ (inner ℝ (z - z₀) (e (φ + π / 2)) : ℝ) ≤ c}
def WindowPrice (b : ℝ) : Prop :=
  ∃ σ₀ > 0, ∃ C : ℝ, ∀ (Y : Finset R2d) (𝒯 : Finset (Finset R2d)), Sep (Y : Set R2d) → IsDelaunay Y 𝒯 →
    ∀ (z₀ : R2d) (φ ℓ h σ m θ θ' : ℝ) (o o' : R2d), 1 ≤ ℓ → 0 < h → h ≤ 1 / 8 → 100 ≤ h * ℓ → 0 ≤ σ → σ ≤ σ₀ → 0 ≤ m → 0 < tiltDist θ θ' →
      CleanOn 𝒯 (slab z₀ φ (ℓ / 2 + 10) (-(5 * h * ℓ) - 10) (5 * h * ℓ + 10)) →
      Fits (unitLattice θ o) Y (slab z₀ φ (ℓ / 2 + 10) (h * ℓ) (5 * h * ℓ)) σ m →
      Fits (unitLattice θ' o') Y (slab z₀ φ (ℓ / 2 + 10) (-(5 * h * ℓ)) (-(h * ℓ))) σ m →
      b * ℓ - C * (1 / tiltDist θ θ' + σ * ℓ + m / (h * ℓ) + h * ℓ + 1) ≤ exIn 𝒯 (slab z₀ φ (ℓ / 2) (-(5 * h * ℓ)) (5 * h * ℓ))
def RimWindowPrice (b : ℝ) : Prop :=
  ∃ σ₀ > 0, ∃ C : ℝ, ∀ (A : Finset R2d) (𝒯 : Finset (Finset R2d)), Erdos99Lean.IsBareHoop A → IsDelaunay A 𝒯 → (∀ T ∈ 𝒯, AdmissibleF T) →
    ∀ (z₀ : R2d) (φ ℓ h σ m ζ θ : ℝ) (o : R2d), 1 ≤ ℓ → 0 < h → h ≤ 1 / 8 → 100 ≤ h * ℓ → 0 ≤ σ → σ ≤ σ₀ → 0 ≤ m → 0 < ζ →
      slab z₀ φ (ℓ / 2 + 10) (-(3 * h * ℓ) - 10) (-(h * ℓ / 8)) ⊆ hull A →
      (∀ z ∈ hull A, |(inner ℝ (z - z₀) (e φ) : ℝ)| ≤ ℓ / 2 + 10 → (inner ℝ (z - z₀) (e (φ + π / 2)) : ℝ) ≤ h * ℓ / 8) →
      Fits (unitLattice θ o) A (slab z₀ φ (ℓ / 2 + 10) (-(3 * h * ℓ)) (-(h * ℓ / 2))) σ m →
      (∀ p ∈ A, ∀ β : ℝ, p + e β ∈ A → segment ℝ p (p + e β) ⊆ frontier (hull A) →
        p ∈ slab z₀ φ (ℓ / 2 + 10) (-(h * ℓ / 8)) (h * ℓ / 8) → ζ ≤ tiltDist β θ) →
      b * ℓ - C * (1 / ζ + σ * ℓ + m / (h * ℓ) + h * ℓ + 1) ≤ exIn 𝒯 (slab z₀ φ (ℓ / 2) (-(3 * h * ℓ)) (h * ℓ / 8))
def IsRun (A : Finset R2d) (v : ℕ → R2d) (N : ℕ) : Prop :=
  (∀ j ≤ N, v j ∈ A) ∧ ∀ j < N, dist (v j) (v (j + 1)) = 1 ∧ ∀ p ∈ A, 0 ≤ cross (v (j + 1) - v j) (p - v j)
def col (A : Finset R2d) (c : R2d) (v : ℕ → R2d) (N : ℕ) : Set R2d :=
  {z ∈ hull A | 0 ≤ cross (v 0 - c) (z - c) ∧ 0 ≤ cross (z - c) (v N - c)}
def depth (A : Finset R2d) (z : R2d) : ℝ := Metric.infDist z (frontier (hull A))
def awayFromEnds (c : R2d) (v : ℕ → R2d) (N : ℕ) : Set R2d :=
  {z | 10 ≤ Metric.infDist z (segment ℝ c (v 0)) ∧ 10 ≤ Metric.infDist z (segment ℝ c (v N))}
def FlatRunWall : Prop :=
  ∃ η₁ > 0, ∃ C : ℝ, ∀ τ₀ : ℝ, GoodTilt τ₀ → ∀ η : ℝ, 0 < η → η ≤ η₁ → ∃ r > 0, ∃ R₁ : ℝ, 40 ≤ R₁ ∧
    ∀ (A : Finset R2d) (𝒯 : Finset (Finset R2d)) (c : R2d) (v : ℕ → R2d) (N : ℕ) (h β d τ θ : ℝ) (o : R2d),
      Erdos99Lean.IsMinimalOptimum A.card A → Erdos99Lean.IsBareHoop A → IsDelaunay A 𝒯 →
      (∀ a ∈ A, a ∈ frontier (hull A) → |dist a c - Metric.diam (A : Set R2d) / 2| ≤ 1.1 * √(Metric.diam (A : Set R2d))) →
      IsRun A v N → (N : ℝ) ≤ Metric.diam (A : Set R2d) / 4 → R₁ / η ≤ N → 0 < h → h ≤ 1 / 8 → 110 ≤ h * N →
      0 < d → v N - v 0 = d • e β → (∀ j ≤ N, |cross (e β) (v j - v 0)| ≤ η) →
      Fits (unitLattice θ o) A ({z ∈ col A c v N | h * N ≤ depth A z ∧ depth A z ≤ 2 * h * N} ∩ awayFromEnds c v N) η (η * h * (N : ℝ) ^ 2) →
      GoodTilt τ → |τ - τ₀| ≤ 2 * r → tiltDist θ (β - τ) ≤ 10 * η / N →
      w τ ≤ exIn 𝒯 {z ∈ col A c v N | depth A z ≤ 3 * h * N} / N + C * (h + √η)
def NoCoincidence (τ : ℝ) : Prop := ∀ q ∈ dualLat 0, q ∈ dualLat τ → q = 0
structure IsWindow (Y : Finset R2d) (𝒯 : Finset (Finset R2d)) (φ ℓ h η τ : ℝ) : Prop where
  sep : Sep (Y : Set R2d)
  del : IsDelaunay Y 𝒯
  clean : CleanOn 𝒯 (slab 0 φ (ℓ / 2 + 10) (-(4 * h * ℓ) - 10) (4 * h * ℓ + 10))
  up : ∃ (θ : ℝ) (o : R2d), tiltDist θ 0 ≤ η / ℓ ∧ Fits (unitLattice θ o) Y (slab 0 φ (ℓ / 2 + 10) (h * ℓ) (4 * h * ℓ)) η (η * h * ℓ ^ 2)
  low : ∃ (θ : ℝ) (o : R2d), tiltDist θ τ ≤ η / ℓ ∧ Fits (unitLattice θ o) Y (slab 0 φ (ℓ / 2 + 10) (-(4 * h * ℓ)) (-(h * ℓ))) η (η * h * ℓ ^ 2)
def windowEx (𝒯 : Finset (Finset R2d)) (φ ℓ h : ℝ) : ℝ := exIn 𝒯 (slab 0 φ (ℓ / 2) (-(4 * h * ℓ)) (4 * h * ℓ))
def ZigzagWall : Prop :=
  ∀ M : ℝ, ∃ η₁ > 0, ∃ C : ℝ, ∀ τ₀ : ℝ, NoCoincidence τ₀ → ∀ η : ℝ, 0 < η → η ≤ η₁ → ∃ L₀ : ℝ, ∃ r > 0,
    ∀ (τ h : ℝ) (Y Y' : Finset R2d) (𝒯 𝒯' : Finset (Finset R2d)) (φ φ' ℓ ℓ' lam lam' : ℝ), |τ - τ₀| ≤ r → 0 < h → h ≤ η → η ≤ 2 * h →
      1 ≤ ℓ → 1 ≤ ℓ' → L₀ ≤ h * ℓ → L₀ ≤ h * ℓ' → IsWindow Y 𝒯 φ ℓ h η τ → IsWindow Y' 𝒯' φ' ℓ' h η τ →
      0 ≤ lam → 0 ≤ lam' → lam + lam' ≤ M → lam • e (φ + π / 2) + lam' • e (φ' + π / 2) = e (π / 2) →
      eRim τ ≤ lam * (windowEx 𝒯 φ ℓ h / ℓ) + lam' * (windowEx 𝒯' φ' ℓ' h / ℓ') + C * √η
def boxPart (a : R2d) (β ℓ y₁ y₂ : ℝ) : Set R2d :=
  {z | 0 ≤ (inner ℝ (z - a) (e β) : ℝ) ∧ (inner ℝ (z - a) (e β) : ℝ) < ℓ ∧ y₁ ≤ (inner ℝ (z - a) (e (β + π / 2)) : ℝ) ∧ (inner ℝ (z - a) (e (β + π / 2)) : ℝ) < y₂}
structure GoodBox (κ ϑ η₂ η x : ℝ) (Y : Finset R2d) (𝒯 : Finset (Finset R2d)) (a : R2d) (β ℓ H : ℝ) : Prop where
  low : 4 * κ * ℓ ≤ H
  high : H ≤ 200 * ℓ
  clean : CleanOn 𝒯 (Metric.cthickening 10 (boxPart a β ℓ 0 H))
  exTop : exIn 𝒯 (boxPart a β ℓ (H - κ * ℓ) H) ≤ ϑ * ℓ
  exBot : exIn 𝒯 (boxPart a β ℓ 0 (κ * ℓ)) ≤ ϑ * ℓ
  top : ∃ (θ : ℝ) (o : R2d), tiltDist θ β ≤ 4 * η / ℓ ∧ Fits (unitLattice θ o) Y (boxPart a β ℓ (H - κ * ℓ) H) η₂ (η₂ * κ ^ 2 * ℓ ^ 2)
  bot : ∃ (θ : ℝ) (o : R2d), tiltDist θ (β + π / 6 + x) ≤ 4 * η / ℓ ∧ Fits (unitLattice θ o) Y (boxPart a β ℓ 0 (κ * ℓ)) η₂ (η₂ * κ ^ 2 * ℓ ^ 2)
def BoxPrice (b : ℝ) : Prop :=
  ∃ c₁ > 0, ∀ κ : ℝ, 0 < κ → κ ≤ 1 / 100 → ∀ ε : ℝ, 0 < ε → ε < 1 / 100 → ∃ η₀ > 0, ∀ η : ℝ, 0 < η → η ≤ η₀ → ∃ N₀ : ℝ, ∃ xB > 0,
    ∀ (Y : Finset R2d) (𝒯 : Finset (Finset R2d)) (a : R2d) (β ℓ H x : ℝ), Sep (Y : Set R2d) → IsDelaunay Y 𝒯 → 1 ≤ ℓ → N₀ ≤ ℓ → |x| ≤ xB →
      GoodBox κ (κ * b / 16) (c₁ * κ * η) η x Y 𝒯 a β ℓ H → (cStar - ε) * ℓ < exIn 𝒯 (boxPart a β ℓ 0 H)
theorem exIn_mono {𝒯 : Finset (Finset R2d)} {U V : Set R2d} (hUV : U ⊆ V) (h : ∀ T ∈ 𝒯, centroid T ∈ V → 0 ≤ exF T) : exIn 𝒯 U ≤ exIn 𝒯 V := by
  classical
  unfold exIn
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun T hT => ?_) (fun T hT _ => ?_)
  · rw [Finset.mem_filter] at hT ⊢
    exact ⟨hT.1, hUV hT.2⟩
  · rw [Finset.mem_filter] at hT
    exact h T hT.1 hT.2
end
end E99Hoop
end

section -- E99Hoop.Interfaces.RimFacts
open scoped EuclideanGeometry Topology
open Real Filter MeasureTheory
namespace E99Hoop
noncomputable section
theorem continuous_e : Continuous e := by
  unfold e
  fun_prop
theorem dist_e_e (α β : ℝ) : dist (e α) (e β) = 2 * |Real.sin ((α - β) / 2)| := by
  have h1 := Real.cos_two_mul ((α - β) / 2)
  rw [show 2 * ((α - β) / 2) = α - β by ring] at h1
  have h2 := Real.sin_sq_add_cos_sq ((α - β) / 2)
  refine (pow_left_inj₀ dist_nonneg (by positivity) two_ne_zero).1 ?_
  rw [dist_eq_norm, norm_sub_sq_real, norm_e, norm_e, inner_e_e, mul_pow, sq_abs]
  linarith
theorem neg_le_sin {x : ℝ} (h : 0 ≤ x) : -x ≤ Real.sin x := by
  rcases le_total x π with h1 | h1
  · linarith [Real.sin_nonneg_of_nonneg_of_le_pi h h1]
  · linarith [Real.neg_one_le_sin x, Real.pi_gt_three]
theorem abs_sin_le_self (x : ℝ) : |Real.sin x| ≤ |x| := by
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h, abs_le]
    exact ⟨neg_le_sin h, Real.sin_le h⟩
  · have h' : 0 ≤ -x := neg_nonneg.2 h
    rw [← abs_neg (Real.sin x), ← Real.sin_neg, abs_of_nonpos h, abs_le]
    exact ⟨neg_le_sin h', Real.sin_le h'⟩
def arcLen : Measure R2d := (volume.restrict turn).map e
instance : IsFiniteMeasure arcLen := by
  unfold arcLen
  infer_instance
theorem arcLen_real {B : Set R2d} (hB : MeasurableSet B) : arcLen.real B = volume.real (e ⁻¹' B ∩ turn) := by
  rw [arcLen, map_measureReal_apply continuous_e.measurable hB, measureReal_restrict_apply (continuous_e.measurable hB)]
theorem near_angle {α : ℝ} (hα : α ∈ Set.Ioo 0 (2 * π)) : ∀ᶠ r : ℝ in 𝓝[>] 0,
    Metric.closedBall α r ⊆ e ⁻¹' Metric.closedBall (e α) r ∩ turn ∧
      e ⁻¹' Metric.closedBall (e α) r ∩ turn ⊆ Metric.closedBall α (2 * Real.arcsin (r / 2)) := by
  have hπ := Real.pi_pos
  set m := max α (2 * π - α) with hm
  have hm2 : m < 2 * π := max_lt hα.2 (by linarith [hα.1])
  have h1 : ∀ᶠ r : ℝ in 𝓝[>] 0, r < min α (2 * π - α) :=
    nhdsWithin_le_nhds (eventually_lt_nhds (lt_min hα.1 (by linarith [hα.2])))
  have h2 : ∀ᶠ r : ℝ in 𝓝[>] 0, r < 2 := nhdsWithin_le_nhds (eventually_lt_nhds two_pos)
  have h3 : ∀ᶠ r : ℝ in 𝓝[>] 0, Real.arcsin (r / 2) < π - m / 2 := by
    have hc : Tendsto (fun r : ℝ => Real.arcsin (r / 2)) (𝓝 0) (𝓝 (Real.arcsin (0 / 2))) :=
      (Real.continuous_arcsin.comp (continuous_id.div_const 2)).tendsto 0
    rw [zero_div, Real.arcsin_zero] at hc
    exact nhdsWithin_le_nhds (hc.eventually_lt_const (by linarith))
  filter_upwards [h1, h2, h3, self_mem_nhdsWithin] with r hr1 hr2 hr3 hr0
  have hr0 : 0 < r := hr0
  constructor
  · intro t ht
    rw [Metric.mem_closedBall, Real.dist_eq] at ht
    have h4 := abs_le.1 ht
    have h5 := lt_min_iff.1 hr1
    refine ⟨?_, by constructor <;> linarith⟩
    rw [Set.mem_preimage, Metric.mem_closedBall, dist_e_e]
    have h6 := abs_sin_le_self ((t - α) / 2)
    rw [abs_div, abs_two] at h6
    linarith
  · rintro t ⟨ht1, ht2⟩
    rw [Set.mem_preimage, Metric.mem_closedBall, dist_e_e] at ht1
    rw [Metric.mem_closedBall, Real.dist_eq]
    set y := |t - α| / 2 with hy
    have hy0 : 0 ≤ y := by positivity
    have hym : y ≤ m / 2 := by
      have : |t - α| ≤ m := abs_le.2 ⟨by linarith [le_max_left α (2 * π - α), ht2.1], by linarith [le_max_right α (2 * π - α), ht2.2]⟩
      linarith
    have hsin : Real.sin y ≤ r / 2 := by
      have h4 : |Real.sin ((t - α) / 2)| = |Real.sin y| := by
        rw [hy]
        rcases abs_cases (t - α) with ⟨h, -⟩ | ⟨h, -⟩
        · rw [h]
        · rw [h, neg_div, Real.sin_neg, abs_neg]
      rw [h4] at ht1
      linarith [le_abs_self (Real.sin y)]
    have hs0 : 0 ≤ Real.arcsin (r / 2) := Real.arcsin_nonneg.2 (by positivity)
    have hs1 : Real.sin (Real.arcsin (r / 2)) = r / 2 := Real.sin_arcsin (by linarith) (by linarith)
    by_contra hlt
    have hlt : Real.arcsin (r / 2) < y := by linarith [not_le.1 hlt]
    rcases le_total y (π / 2) with h7 | h7
    · have := Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) h7 hlt
      linarith
    · have := Real.sin_lt_sin_of_lt_of_le_pi_div_two (x := Real.arcsin (r / 2)) (y := π - y) (by linarith) (by linarith) (by linarith)
      rw [Real.sin_pi_sub] at this
      linarith
theorem arcLen_ball {α : ℝ} (hα : α ∈ Set.Ioo 0 (2 * π)) :
    Tendsto (fun r : ℝ => arcLen.real (Metric.closedBall (e α) r) / (2 * r)) (𝓝[>] 0) (𝓝 1) := by
  have hd : HasDerivAt (fun r : ℝ => 2 * Real.arcsin (r / 2)) 1 0 := by
    have h1 : HasDerivAt (fun r : ℝ => r / 2) (1 / 2) 0 := (hasDerivAt_id (0 : ℝ)).div_const 2
    have h2 : HasDerivAt Real.arcsin (1 / √(1 - (0 / 2 : ℝ) ^ 2)) (0 / 2 : ℝ) := Real.hasDerivAt_arcsin (by norm_num) (by norm_num)
    refine ((h2.comp (0 : ℝ) h1).const_mul 2).congr_deriv ?_
    norm_num
  have hs : Tendsto (fun r : ℝ => 2 * Real.arcsin (r / 2) / r) (𝓝[>] 0) (𝓝 1) := by
    have := (hasDerivAt_iff_tendsto_slope.1 hd).mono_left (nhdsWithin_mono (0 : ℝ) (fun _ hz => ne_of_gt hz : Set.Ioi (0 : ℝ) ⊆ {(0 : ℝ)}ᶜ))
    refine this.congr fun r => ?_
    simp [slope_def_field]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hs ?_ ?_
  · filter_upwards [near_angle hα, self_mem_nhdsWithin] with r hr hr0
    have hr0 : 0 < r := hr0
    rw [arcLen_real Metric.isClosed_closedBall.measurableSet, le_div_iff₀ (by positivity), one_mul]
    have := measureReal_mono (μ := volume) hr.1 ((measure_mono Set.inter_subset_right).trans_lt measure_Ioc_lt_top).ne
    rwa [Real.volume_real_closedBall hr0.le] at this
  · filter_upwards [near_angle hα, self_mem_nhdsWithin] with r hr hr0
    have hr0 : 0 < r := hr0
    have h0 : 0 ≤ Real.arcsin (r / 2) := Real.arcsin_nonneg.2 (by positivity)
    rw [arcLen_real Metric.isClosed_closedBall.measurableSet, div_le_div_iff₀ (by positivity) hr0]
    have := measureReal_mono (μ := volume) hr.2 (by rw [Real.volume_closedBall]; exact ENNReal.ofReal_ne_top)
    rw [Real.volume_real_closedBall (by positivity)] at this
    nlinarith
theorem ae_Ioo : ∀ᵐ α ∂(volume.restrict turn), α ∈ Set.Ioo 0 (2 * π) := by
  have h : ∀ᵐ α : ℝ, α ≠ 2 * π := by simp [ae_iff, measure_singleton]
  filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae h] with α h1 h2
  exact ⟨h1.1, lt_of_le_of_ne h1.2 h2⟩
theorem density_eq (μ : Measure R2d) [IsFiniteMeasure μ] {a : ℝ → ℝ}
    (ha : ∀ᵐ α, Tendsto (fun r : ℝ => μ.real (Metric.closedBall (e α) r) / (2 * r)) (𝓝[>] 0) (𝓝 (a α))) :
    ∀ᵐ α ∂(volume.restrict turn), a α = (μ.rnDeriv arcLen (e α)).toReal := by
  have h1 : ∀ᵐ α ∂(volume.restrict turn), Tendsto (fun r : ℝ => μ (Metric.closedBall (e α) r) / arcLen (Metric.closedBall (e α) r)) (𝓝[>] 0)
      (𝓝 (μ.rnDeriv arcLen (e α))) := ae_of_ae_map continuous_e.measurable.aemeasurable (Besicovitch.ae_tendsto_rnDeriv μ arcLen)
  have h2 : ∀ᵐ α ∂(volume.restrict turn), μ.rnDeriv arcLen (e α) < ⊤ :=
    ae_of_ae_map continuous_e.measurable.aemeasurable (Measure.rnDeriv_lt_top μ arcLen)
  filter_upwards [h1, h2, ae_restrict_of_ae ha, ae_Ioo] with α h1 h2 h3 h4
  have h5 := ((ENNReal.tendsto_toReal h2.ne).comp h1).mul (arcLen_ball h4)
  rw [mul_one] at h5
  refine tendsto_nhds_unique h3 (h5.congr' ?_)
  filter_upwards [near_angle h4, self_mem_nhdsWithin] with r hr hr0
  have hr0 : 0 < r := hr0
  have hpos : 0 < arcLen.real (Metric.closedBall (e α) r) := by
    rw [arcLen_real Metric.isClosed_closedBall.measurableSet]
    have := measureReal_mono (μ := volume) hr.1 ((measure_mono Set.inter_subset_right).trans_lt measure_Ioc_lt_top).ne
    rw [Real.volume_real_closedBall hr0.le] at this
    linarith
  simp only [Function.comp_apply, ENNReal.toReal_div]
  rw [← measureReal_def, ← measureReal_def]
  field_simp
theorem rimMass : RimMass := by
  intro A L
  have hd := density_eq L.μ L.a_lim
  have hm : AEMeasurable e (volume.restrict turn) := continuous_e.measurable.aemeasurable
  have hi : Integrable (fun x => (L.μ.rnDeriv arcLen x).toReal) arcLen := Measure.integrable_toReal_rnDeriv
  have hi' : IntegrableOn L.a turn := ((integrable_map_measure hi.aestronglyMeasurable hm).1 hi).congr (hd.mono fun α h => h.symm)
  refine ⟨hi', ?_⟩
  have h1 : ∫ α in turn, L.a α = ∫ x, (L.μ.rnDeriv arcLen x).toReal ∂arcLen := by
    rw [integral_congr_ae hd]
    exact (integral_map hm hi.aestronglyMeasurable).symm
  have h2 : ∀ᵐ x ∂arcLen, x ∈ Metric.sphere (0 : R2d) 1 := by
    refine (ae_map_iff hm Metric.isClosed_sphere.measurableSet).2 (Eventually.of_forall fun α => ?_)
    change dist (e α) 0 = 1
    rw [dist_zero_right, norm_e]
  have h3 : ∫ x, (L.μ.rnDeriv arcLen x).toReal ∂arcLen ≤ L.μ.real (Metric.sphere (0 : R2d) 1) := by
    have := Measure.setIntegral_toReal_rnDeriv_le (μ := L.μ) (ν := arcLen) (s := Metric.sphere (0 : R2d) 1) (measure_ne_top _ _)
    rwa [Measure.restrict_eq_self_of_ae_mem h2] at this
  have h4 : L.μ.real (Metric.sphere (0 : R2d) 1) + L.μ.real (Metric.ball (0 : R2d) 1) = L.μ.real (Metric.closedBall (0 : R2d) 1) := by
    rw [← Metric.sphere_union_ball, measureReal_union Metric.sphere_disjoint_ball Metric.isOpen_ball.measurableSet]
  rw [h1]
  unfold HoopLimit.inner HoopLimit.mass
  linarith
def gapArea (E : Set R2d) (α r : ℝ) : ℝ := volume.real ((Metric.ball 0 1 ∩ Metric.ball (e α) r) \ E)
theorem gapArea_mono (E : Set R2d) (α : ℝ) {r r' : ℝ} (h : r ≤ r') : gapArea E α r ≤ gapArea E α r' :=
  measureReal_mono (Set.sdiff_subset_sdiff_left (Set.inter_subset_inter_right _ (Metric.ball_subset_ball h)))
    ((measure_mono (Set.sdiff_subset.trans Set.inter_subset_left)).trans_lt measure_ball_lt_top).ne
theorem measurable_gapArea {E : Set R2d} (hE : MeasurableSet E) (r : ℝ) : Measurable fun α => gapArea E α r := by
  have h : MeasurableSet {p : ℝ × R2d | p.2 ∈ Metric.ball (0 : R2d) 1 \ E ∧ dist p.2 (e p.1) < r} :=
    (measurable_snd (Metric.isOpen_ball.measurableSet.diff hE)).inter
      (isOpen_lt (continuous_snd.dist (continuous_e.comp continuous_fst)) continuous_const).measurableSet
  have h2 := (measurable_measure_prodMk_left (ν := (volume : Measure R2d)) h).ennreal_toReal
  convert h2 using 2 with α
  rw [gapArea, measureReal_def]
  congr 2
  ext z
  simp only [Set.mem_sdiff, Set.mem_inter_iff, Metric.mem_ball, Set.mem_preimage, Set.mem_ofPred_eq]
  tauto
theorem hasTrace_iff (E : Set R2d) (α : ℝ) :
    HasTrace E α ↔ ∀ k : ℕ, ∃ j : ℕ, ∀ q : ℚ, 0 < (q : ℝ) → (q : ℝ) < 1 / (j + 1) → gapArea E α q ≤ 1 / (k + 1) * (q : ℝ) ^ 2 := by
  constructor
  · intro h k
    have h1 : ∀ᶠ r : ℝ in 𝓝[>] 0, gapArea E α r / r ^ 2 < 1 / ((k : ℝ) + 1) := h.eventually_lt_const (by positivity)
    obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h1
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt (show (0 : ℝ) < u from hu)
    refine ⟨j, fun q hq0 hq1 => ?_⟩
    have h2 : gapArea E α q / (q : ℝ) ^ 2 < 1 / ((k : ℝ) + 1) := hsub ⟨hq0, hq1.trans hj⟩
    rw [div_lt_iff₀ (by positivity)] at h2
    exact h2.le
  · intro h
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (show (0 : ℝ) < ε / 4 by positivity)
    obtain ⟨j, hj⟩ := h k
    have hj0 : (0 : ℝ) < 1 / ((j : ℝ) + 1) / 2 := by positivity
    filter_upwards [nhdsWithin_le_nhds (eventually_lt_nhds hj0), self_mem_nhdsWithin] with r hr1 hr0
    have hr0 : 0 < r := hr0
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show r < 2 * r by linarith)
    have h1 := hj q (hr0.trans hq1) (by linarith)
    have h2 := gapArea_mono E α hq1.le
    have h3 : (q : ℝ) ^ 2 ≤ (2 * r) ^ 2 := pow_le_pow_left₀ (hr0.trans hq1).le hq2.le 2
    have h4 : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    have h5 : gapArea E α r < ε * r ^ 2 := by
      have h6 := mul_le_mul_of_nonneg_left h3 h4.le
      have h7 := mul_lt_mul_of_pos_right hk (show 0 < (2 * r) ^ 2 by positivity)
      linarith [show ε / 4 * (2 * r) ^ 2 = ε * r ^ 2 by ring]
    have h8 : 0 ≤ gapArea E α r := measureReal_nonneg
    change dist (gapArea E α r / r ^ 2) 0 < ε
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), div_lt_iff₀ (by positivity)]
    exact h5
theorem measurableSet_trace {E : Set R2d} (hE : MeasurableSet E) : MeasurableSet {α | HasTrace E α} := by
  have h : {α | HasTrace E α} = ⋂ k : ℕ, ⋃ j : ℕ, ⋂ (q : ℚ) (_ : 0 < (q : ℝ)) (_ : (q : ℝ) < 1 / (j + 1)),
      {α | gapArea E α q ≤ 1 / (k + 1) * (q : ℝ) ^ 2} := by
    ext α
    simp only [Set.mem_iInter, Set.mem_iUnion, Set.mem_ofPred_eq]
    exact hasTrace_iff E α
  rw [h]
  exact MeasurableSet.iInter fun k => MeasurableSet.iUnion fun j => MeasurableSet.iInter fun q => MeasurableSet.iInter fun _ =>
    MeasurableSet.iInter fun _ => measurableSet_le (measurable_gapArea hE q) measurable_const
def TraceCover : Prop :=
  ∀ (A : ℕ → Finset R2d), HoopSeq A → ∀ L : HoopLimit A, ∀ᵐ α, ∃ i, α ∈ L.K i
theorem traceParts_of_cover (h : TraceCover) : TraceParts := fun A hA L => ⟨fun i => measurableSet_trace (L.meas i), h A hA L⟩
end
end E99Hoop
end

section -- Erdos99Lean.Ledger
open scoped EuclideanGeometry
open scoped Classical
namespace Erdos99Lean
noncomputable def ledgerA0 (D : ℝ) : ℝ := 20400 * Real.sqrt D + 11938
noncomputable def ledgerA2 (D : ℝ) : ℝ := 950030000 * Real.sqrt D + 59690
noncomputable def ledgerED (D : ℝ) : ℝ := 8160 * Real.sqrt D + 2404
noncomputable def ledgerAEta (D η : ℝ) : ℝ := (2040 * Real.sqrt D + 597) / η
theorem pi_lt_ledger : Real.pi < 3927 / 1250 := lt_of_lt_of_eq Real.pi_lt_d4 (by norm_num)
theorem ledger_ends_N2 {D : ℝ} (hD : 0 < D) (r : ℕ) (hr : (r : ℝ) * (D / 20) < 2 * (95 / 2) * Real.pi * D) :
    2 * r ≤ 11938 := by
  have hpi := pi_lt_ledger
  have h1 : (r : ℝ) < 1900 * Real.pi := by
    by_contra hc
    rw [not_lt] at hc
    have := mul_le_mul_of_nonneg_right hc hD.le
    linarith
  have h2 : (r : ℝ) < 5970 := by linarith
  have h3 : r < 5970 := by exact_mod_cast h2
  omega
theorem ledger_ends_a2 {D : ℝ} (hD : 0 < D) (r : ℕ) (hr : (r : ℝ) * (D / 100) < 2 * (95 / 2) * Real.pi * D) :
    2 * r ≤ 59690 := by
  have hpi := pi_lt_ledger
  have h1 : (r : ℝ) < 9500 * Real.pi := by
    by_contra hc
    rw [not_lt] at hc
    have := mul_le_mul_of_nonneg_right hc hD.le
    linarith
  have h2 : (r : ℝ) < 29846 := by linarith
  have h3 : r < 29846 := by exact_mod_cast h2
  omega
theorem ledger_ends_gamma {D : ℝ} (hD : 0 < D) (r : ℕ) (hr : (r : ℝ) * (D / 8) < 2 * (95 / 2) * Real.pi * D) :
    r ≤ 2400 := by
  have hpi := pi_lt_ledger
  have h1 : (r : ℝ) < 760 * Real.pi := by
    by_contra hc
    rw [not_lt] at hc
    have := mul_le_mul_of_nonneg_right hc hD.le
    linarith
  have h2 : (r : ℝ) < 2400 := by linarith
  have h3 : r < 2400 := by exact_mod_cast h2
  omega
theorem ledger_coupled_a2 {D : ℝ} (hD : 0 < D) (t : ℝ)
    (ht : t * (D / 100) ^ 2 ≤ 950029 / 10 * (D ^ 2 * Real.sqrt D)) : t ≤ 950030000 * Real.sqrt D := by
  have hs := Real.sqrt_nonneg D
  have hD2 : 0 < D ^ 2 := by positivity
  have h1 : t ≤ 950029000 * Real.sqrt D := by
    by_contra hc
    rw [not_le] at hc
    have := mul_lt_mul_of_pos_right hc hD2
    nlinarith
  linarith
theorem IsLexMinimalOptimum.ledger_count {n : ℕ} {A : Finset R2d} (hA : IsLexMinimalOptimum n A) :
    (ellOut (core A) : ℝ) + (excessB (core A) : ℝ) ≤ 2 * ((diamEdges A).card : ℝ) := by
  have h := hA.ellOut_add_excessB_le
  have h' := (Int.cast_le (R := ℝ)).2 h
  push_cast at h'
  linarith
theorem IsLexMinimalOptimum.ledger_walk {n : ℕ} {A : Finset R2d} (hA : IsLexMinimalOptimum n A) :
    (excessB (core A) : ℝ) + ∑ k ∈ Finset.Icc 3 (ellOut (core A)), ((k : ℝ) - 2) * (walkNum A k : ℝ) +
      2 * (((edgesT A).card : ℝ) - ((diamEdges A).card : ℝ)) ≤ (walkNum A 1 : ℝ) := by
  have h := hA.walk_form
  have h' := (Int.cast_le (R := ℝ)).2 h
  push_cast at h'
  linarith
structure LedgerCensus where
  D : ℝ
  X : ℝ
  m : ℝ
  nDiam : ℝ
  L : ℝ
  n1 : ℝ
  n2 : ℝ
  Smid : ℝ
  Nmid : ℝ
  Pbay : ℝ
  Nbay : ℝ
  W3 : ℝ
  nS : ℝ
  nO : ℝ
  ps : ℝ
  nR : ℝ
  nK : ℝ
  cells : ℝ
  nPool : ℝ
  nBoth : ℝ
  nLong : ℝ
  nFeed : ℝ
  giant : Finset ℕ
  cw : ℕ → ℝ
  qf : ℕ → ℝ
  rest : ℝ
  n2Coupled : ℝ
  n2Pool : ℝ
  n2Bad : ℝ
  n2Far : ℝ
  rBad2 : ℕ
  hD : 0 < D
  hX : 0 ≤ X
  hn1 : 0 ≤ n1
  hn2 : 0 ≤ n2
  hSmid : 0 ≤ Smid
  hNmid : 0 ≤ Nmid
  hNbay : 0 ≤ Nbay
  hS : 0 ≤ nS
  hO : 0 ≤ nO
  count : L + X ≤ 2 * nDiam
  walk : X + W3 + 2 * (m - nDiam) ≤ n1
  hopf : nDiam ≤ m
  mPi : m ≤ Real.pi * D
  lenSplit : L = n1 + 2 * n2 + Smid + 2 * Nmid + Pbay
  walkSplit : m = n1 + n2 + Nmid + Nbay
  excessSplit : W3 = Smid + (Pbay - 2 * Nbay)
  midLe : Nmid ≤ Smid
  baySides : Nbay * (D / 10) ≤ Pbay
  pools : ps ≤ 5 * X
  nt2 : n1 ≤ ledgerA0 D + 5 * X + nS
  n2Split : n2 ≤ n2Coupled + n2Pool + n2Bad + n2Far
  n2CoupledLe : n2Coupled * (D / 100) ^ 2 ≤ 950029 / 10 * (D ^ 2 * Real.sqrt D)
  n2PoolLe : n2Pool ≤ ps
  n2BadLe : n2Bad ≤ 2 * (rBad2 : ℝ)
  rBad2Lt : (rBad2 : ℝ) * (D / 100) < 2 * (95 / 2) * Real.pi * D
  n2FarLe : n2Far ≤ Pbay - nS
  ribbonEnds : 2 * nO = L + ps - 2 * nS
  ribbons : 2 * nR = L + ps
  sizeCells : nK ≤ cells + 2 * m + X - 2
  cellsLin : cells ≤ nO * nR
  unitSplit : n1 ≤ nPool + nBoth + nLong + nFeed
  poolLe : nPool ≤ 5 * X
  bothLe : nBoth ≤ 4
  longLe : nLong ≤ 8160 * Real.sqrt D + 2400
  feedEq : nFeed = ∑ b ∈ giant, qf b
  giantLen : ∀ b ∈ giant, qf b + 45 / 100 * D - 1 ≤ cw b
  giantSplit : W3 = ∑ b ∈ giant, (cw b - 2) + rest
  restNonneg : 0 ≤ rest
  sFeed : nS ≤ nFeed
namespace LedgerCensus
theorem nbay_le (h : LedgerCensus) : h.Nbay ≤ 20 * Real.pi := by
  have hD := h.hD
  have hP : h.Pbay ≤ 2 * Real.pi * h.D := by
    linarith [h.lenSplit, h.count, h.hopf, h.mPi, h.hX, h.hn1, h.hn2, h.hSmid, h.hNmid]
  by_contra hc
  rw [not_le] at hc
  have := mul_lt_mul_of_pos_right hc hD
  linarith [h.baySides]
theorem ledger_a (h : LedgerCensus) : h.Smid + (h.Pbay - h.nS) ≤ ledgerA0 h.D + 4 * h.X + 2 * h.Nbay := by
  linarith [h.walk, h.excessSplit, h.hopf, h.nt2]
theorem ledger_b (h : LedgerCensus) : h.n2 ≤ ledgerA2 h.D + 5 * h.X + (h.Pbay - h.nS) := by
  have h1 := ledger_coupled_a2 h.hD h.n2Coupled h.n2CoupledLe
  have h2 := ledger_ends_a2 h.hD h.rBad2 h.rBad2Lt
  have h3 : (2 * h.rBad2 : ℝ) ≤ 59690 := by exact_mod_cast h2
  unfold ledgerA2
  linarith [h.n2Split, h.n2PoolLe, h.pools, h.n2BadLe, h.n2FarLe]
theorem ledger_c (h : LedgerCensus) : h.nO ≤ 2 * ledgerA0 h.D + ledgerA2 h.D + 16 * h.X + 3 * h.Nbay := by
  linarith [h.ledger_a, h.ledger_b, h.nt2, h.ribbonEnds, h.lenSplit, h.midLe, h.pools]
theorem ledger_d (h : LedgerCensus) : h.m ≤ h.nS + 2 * ledgerA0 h.D + ledgerA2 h.D + 14 * h.X + 3 * h.Nbay := by
  linarith [h.ledger_a, h.ledger_b, h.nt2, h.walkSplit, h.midLe]
theorem giant_bound (h : LedgerCensus) :
    (h.giant.card : ℝ) * (45 / 100 * h.D - 3) + h.rest ≤ 4 * h.X + ledgerED h.D := by
  have h1 : ∑ b ∈ h.giant, (h.qf b + (45 / 100 * h.D - 3)) ≤ ∑ b ∈ h.giant, (h.cw b - 2) :=
    Finset.sum_le_sum (fun b hb => by linarith [h.giantLen b hb])
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at h1
  unfold ledgerED
  linarith [h.walk, h.hopf, h.giantSplit, h.unitSplit, h.poolLe, h.bothLe, h.longLe, h.feedEq]
theorem small_excess (h : LedgerCensus) (hD : (33000 : ℝ) ^ 2 ≤ h.D) (hX : h.X ≤ h.D / 20) :
    h.giant = ∅ ∧ h.nS = 0 ∧ h.W3 ≤ 4 * h.X + ledgerED h.D := by
  have hs : (33000 : ℝ) ≤ Real.sqrt h.D := by
    have h1 := Real.sqrt_le_sqrt hD
    rwa [Real.sqrt_sq (by norm_num)] at h1
  have hsq : Real.sqrt h.D ^ 2 = h.D := Real.sq_sqrt h.hD.le
  have hgap : 4 * h.X + ledgerED h.D < 45 / 100 * h.D - 3 := by
    unfold ledgerED
    nlinarith [mul_nonneg (sub_nonneg.2 hs) (sub_nonneg.2 hs)]
  have hG := h.giant_bound
  have hr := h.restNonneg
  have hpos : 0 < 45 / 100 * h.D - 3 := by nlinarith [h.hX]
  have hc : (h.giant.card : ℝ) < 1 := by
    by_contra hc
    rw [not_lt] at hc
    have := mul_le_mul_of_nonneg_right hc hpos.le
    linarith
  have hc' : h.giant.card = 0 := by
    have : h.giant.card < 1 := by exact_mod_cast hc
    omega
  have hg : h.giant = ∅ := Finset.card_eq_zero.1 hc'
  refine ⟨hg, ?_, ?_⟩
  · have h1 := h.sFeed
    rw [h.feedEq, hg, Finset.sum_empty] at h1
    linarith [h.hS]
  · have h1 := h.giantSplit
    rw [hg, Finset.sum_empty] at h1
    rw [hc', Nat.cast_zero, zero_mul, zero_add] at hG
    linarith
theorem ribbons_le (h : LedgerCensus) : h.nR ≤ h.m + 2 * h.X := by
  linarith [h.ribbons, h.count, h.hopf, h.pools]
theorem size_linear (h : LedgerCensus) :
    h.nK ≤ h.nO * (h.m + 2 * h.X) + 2 * h.m + h.X ∧
      h.nK ≤ (16 * h.X + 2 * ledgerA0 h.D + ledgerA2 h.D + 189) * (Real.pi * h.D + 2 * h.X) +
        2 * Real.pi * h.D + h.X := by
  have hR := h.ribbons_le
  have h1 : h.nK ≤ h.nO * (h.m + 2 * h.X) + 2 * h.m + h.X := by
    have := mul_le_mul_of_nonneg_left hR h.hO
    linarith [h.sizeCells, h.cellsLin]
  refine ⟨h1, ?_⟩
  have hpi : Real.pi < 315 / 100 := lt_of_lt_of_eq Real.pi_lt_d2 (by norm_num)
  have hO : h.nO ≤ 16 * h.X + 2 * ledgerA0 h.D + ledgerA2 h.D + 189 := by
    linarith [h.ledger_c, h.nbay_le]
  have hm := h.mPi
  have hmX : 0 ≤ h.m + 2 * h.X := by linarith [h.walkSplit, h.hn1, h.hn2, h.hNmid, h.hNbay, h.hX]
  have h2 := mul_le_mul hO (by linarith : h.m + 2 * h.X ≤ Real.pi * h.D + 2 * h.X) hmX
    (le_trans h.hO hO)
  linarith
structure MantelSplit (h : LedgerCensus) where
  η : ℝ
  small : ℝ
  big : ℝ
  nBig : ℝ
  sGood : ℝ
  sBad : ℝ
  hη : 0 < η
  cellsSplit : h.cells ≤ small + big
  smallLe : small ≤ η * h.D * h.nR
  bigLe : big ≤ nBig ^ 2 / 4
  nBig0 : 0 ≤ nBig
  nBigLe : nBig ≤ h.nO + sGood + sBad
  sGoodLe : sGood * (η * h.D / 2) ≤ 1020 * (h.D * Real.sqrt h.D)
  sBadLt : sBad * (η * h.D / 2) < 2 * (95 / 2) * Real.pi * h.D
theorem MantelSplit.nBig_le {h : LedgerCensus} (M : h.MantelSplit) : M.nBig ≤ h.nO + ledgerAEta h.D M.η := by
  have hD := h.hD
  have hη := M.hη
  have hpi := pi_lt_ledger
  have hg : M.sGood * M.η ≤ 2040 * Real.sqrt h.D := by
    by_contra hc
    rw [not_le] at hc
    have := mul_lt_mul_of_pos_right hc (by linarith : (0 : ℝ) < h.D / 2)
    nlinarith [M.sGoodLe]
  have hb : M.sBad * M.η ≤ 597 := by
    by_contra hc
    rw [not_le] at hc
    have h1 := mul_lt_mul_of_pos_right hc (by linarith : (0 : ℝ) < h.D / 2)
    have h2 := mul_lt_mul_of_pos_right hpi hD
    nlinarith [M.sBadLt]
  have hg' : M.sGood ≤ 2040 * Real.sqrt h.D / M.η := by rw [le_div_iff₀ hη]; exact hg
  have hb' : M.sBad ≤ 597 / M.η := by rw [le_div_iff₀ hη]; exact hb
  unfold ledgerAEta
  rw [add_div]
  linarith [M.nBigLe]
theorem size_mantel (h : LedgerCensus) (M : h.MantelSplit) :
    h.nK ≤ (h.nO + ledgerAEta h.D M.η) ^ 2 / 4 + M.η * h.D * (h.m + 2 * h.X) + 2 * h.m + h.X := by
  have hN := M.nBig_le
  have h0 := M.nBig0
  have hsq : M.nBig ^ 2 ≤ (h.nO + ledgerAEta h.D M.η) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.2 hN) (add_nonneg h0 (le_trans h0 hN))]
  have hηD : 0 ≤ M.η * h.D := (mul_pos M.hη h.hD).le
  have hR := mul_le_mul_of_nonneg_left h.ribbons_le hηD
  linarith [h.sizeCells, M.cellsSplit, M.smallLe, M.bigLe]
theorem size_explicit (h : LedgerCensus) (M : h.MantelSplit) :
    h.nK ≤ 64 * h.X ^ 2 + (8 * h.X * (2 * ledgerA0 h.D + ledgerA2 h.D + 189 + ledgerAEta h.D M.η) +
      (2 * ledgerA0 h.D + ledgerA2 h.D + 189 + ledgerAEta h.D M.η) ^ 2 / 4 +
      M.η * h.D * (Real.pi * h.D + 2 * h.X) + 2 * Real.pi * h.D + h.X) := by
  have h1 := h.size_mantel M
  have hpi : Real.pi < 315 / 100 := lt_of_lt_of_eq Real.pi_lt_d2 (by norm_num)
  have hO : h.nO ≤ 16 * h.X + 2 * ledgerA0 h.D + ledgerA2 h.D + 189 := by
    linarith [h.ledger_c, h.nbay_le]
  have hA : 0 ≤ ledgerAEta h.D M.η := by
    unfold ledgerAEta
    exact div_nonneg (by positivity) M.hη.le
  have h0 : 0 ≤ h.nO + ledgerAEta h.D M.η := add_nonneg h.hO hA
  have hle : h.nO + ledgerAEta h.D M.η ≤
      16 * h.X + (2 * ledgerA0 h.D + ledgerA2 h.D + 189 + ledgerAEta h.D M.η) := by linarith
  have hsq : (h.nO + ledgerAEta h.D M.η) ^ 2 ≤
      (16 * h.X + (2 * ledgerA0 h.D + ledgerA2 h.D + 189 + ledgerAEta h.D M.η)) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.2 hle) (add_nonneg h0 (le_trans h0 hle))]
  have hηD : 0 ≤ M.η * h.D := (mul_pos M.hη h.hD).le
  have hm := mul_le_mul_of_nonneg_left (by linarith [h.mPi] : h.m + 2 * h.X ≤ Real.pi * h.D + 2 * h.X) hηD
  linarith [h.mPi]
end LedgerCensus
end Erdos99Lean
end
