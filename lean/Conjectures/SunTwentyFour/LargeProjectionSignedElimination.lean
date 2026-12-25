import Mathlib
import Conjectures.SunTwentyFour.LargeProjectionSignedElimination.DecompAndTail

open Finset SunD SunLargeProj

set_option maxHeartbeats 800000 in

theorem Conjectures.SunTwentyFour.LargeProjectionSignedElimination : (by
  classical
  let F0 : ℕ → ℕ → ℕ := fun a t => a ^ 4 + (t * (a + 6 * t)) ^ 2
  let L : ℕ := 16 * 3 * 577
  let FourthPowerFree : ℕ → Prop := fun N => 1 ≤ N ∧ ∀ p : ℕ, p.Prime → ¬ (p ^ 4 ∣ N)
  let rho : ℕ → ℕ → ℕ := fun d N =>
    ((Finset.range d ×ˢ Finset.range d).filter (fun z => F0 z.1 z.2 % d = N % d)).card
  let Rlift : ℕ → ℕ → ℕ → (ℕ × ℕ) → ℕ := fun d r N ξ =>
    ((Finset.range d ×ˢ Finset.range d).filter
      (fun z => z.1 % r = ξ.1 % r ∧ z.2 % r = ξ.2 % r ∧ F0 z.1 z.2 % d = N % d)).card
  let chi4 : ℕ → ℤ := fun n =>
    if n % 4 = 1 then 1 else if n % 4 = 3 then -1 else 0
  exact
    ∀ W : ℝ × ℝ → ℝ,
      ContDiff ℝ ⊤ W →
      (∀ u, 0 ≤ W u) →
      (∀ u, W u ≠ 0 →
        (1 : ℝ) / 10 < u.1 ∧ u.1 < (1 : ℝ) / 5 ∧ (1 : ℝ) / 10 < u.2 ∧ u.2 < (1 : ℝ) / 5) →
      ∀ A : ℝ, 0 < A →
        ∃ B C K : ℝ, 0 < B ∧ 0 < C ∧ 0 < K ∧ ∃ N0 : ℕ, 32 ≤ N0 ∧
          ∀ (P N a0 t0 v D1 D2 : ℕ),
            N0 ≤ P → P ^ 4 ≤ N → N ≤ 2 * P ^ 4 →
            FourthPowerFree N →
            a0 < L → t0 < L → v ≤ 2 →
            (∃ u : ℕ, u % 4 = 1 ∧ (F0 a0 t0 + 2 ^ v * u) % 16 = N % 16) →
            P ^ 2 / 4 ≤ D1 → D1 ≤ D2 → D2 ≤ 4 * P ^ 2 →
            let GA : ℝ :=
              (Real.log (P : ℝ)) ^ C * Real.exp (B * (Real.log (Real.log (P : ℝ))) ^ 2)
            let Dset : Finset ℕ :=
              (Finset.Icc D1 D2).filter (fun d => Nat.Coprime d L)
            let box : Finset (ℕ × ℕ) :=
              (Finset.Icc (P / 10) (P / 5) ×ˢ Finset.Icc (P / 10) (P / 5)).filter
                (fun ξ => ξ.1 % L = a0 ∧ ξ.2 % L = t0)
            let Wsum : ℝ :=
              ∑ ξ ∈ box, W ((ξ.1 : ℝ) / (P : ℝ), (ξ.2 : ℝ) / (P : ℝ))
            let Adg : ℕ → ℕ → ℝ := fun d g =>
              (1 / ((g : ℝ) ^ 2)) *
                ∑ ξ ∈ box,
                  W ((ξ.1 : ℝ) / (P : ℝ), (ξ.2 : ℝ) / (P : ℝ)) * (Rlift d (d / g) N ξ : ℝ)
            let Zd : ℕ → ℝ := fun d => ((rho d N : ℝ) / ((d : ℝ) ^ 2)) * Wsum
            |∑ d ∈ Dset,
              ∑ g ∈ (d.divisors.filter Squarefree).filter (fun g : ℕ => GA ≤ (g : ℝ)),
                (chi4 d : ℝ) * ((ArithmeticFunction.moebius g : ℤ) : ℝ) * (Adg d g - Zd d)| ≤
              K * (P : ℝ) ^ 2 / (Real.log (P : ℝ)) ^ A) := by
  classical
  dsimp only
  intro W hW hn hs A hA
  obtain ⟨M,hM,hw⟩ := uniform_W hW hn hs
  obtain ⟨⟨j,hj⟩,⟨k,hk⟩⟩ := loss_bounds
  obtain ⟨b,c,hb,hc,P0,hP0,hin⟩ := euler_inner_sum_bound (A + (j:ℝ)) (by positivity)
  let e := A + (k:ℝ) + 1
  have he : 0 < e := by unfold e; positivity
  obtain ⟨P1,hP1⟩ := Filter.eventually_atTop.1
    ((hj.and hk).and (lg_top.eventually (Filter.eventually_ge_atTop 1)))
  refine ⟨b,4*e,M*c + M,hb,by positivity,by positivity,max P0 P1,
    hP0.trans (le_max_left _ _),?_⟩
  intro P N a0 t0 v D1 D2 hP hl hu hf _ _ _ _ hD _ hD2
  have h0 := (max_le_iff.mp hP).1
  have h32 := hP0.trans h0
  obtain ⟨⟨ho,ht⟩,hlog⟩ := hP1 P (max_le_iff.mp hP).2
  have hpos : 0 < lg P := zero_lt_one.trans_le hlog
  have hD1 : 1 ≤ D1 := by
    have hsq := Nat.pow_le_pow_left h32 2
    omega
  let B := (Icc (P/10) (P/5) ×ˢ Icc (P/10) (P/5)).filter
    (fun z => z.1 % LConst = a0 ∧ z.2 % LConst = t0)
  let w : Pt → ℝ := fun z => W ((z.1:ℝ)/P,(z.2:ℝ)/P)
  have hi : Inner P B := fun z hz => mem_product.mp (mem_filter.mp hz).1
  obtain ⟨u,smp⟩ := sample_exists (by omega) hl hu hf.2 hi
  let V := innerRange P b
  let T := lg P ^ e
  have hT : 1 ≤ T := Real.one_le_rpow hlog he.le
  have hpow : lg P ^ (4*e) = T^4 := by
    rw [mul_comm, ← show (↑(4:ℕ):ℝ) = 4 by norm_num]
    exact Real.rpow_mul_natCast hpos.le e 4
  change |∑ d ∈ mods D1 D2, ∑ g ∈ choices (lg P ^ (4*e) * V) d,
    rawSigned B N w d g| ≤ (M*c + M) * (P:ℝ)^2 / lg P ^ A
  rw [hpow]
  simp_rw [rawSigned_eq]
  have hQ : 0 ≤ c / lg P ^ (A + (j:ℝ)) := by positivity
  refine (two_ranges hD1 hD2 smp (w:=w) (fun _ => hn _) (fun _ => hw _)
    (show 0 ≤ V from (Real.exp_pos _).le) hQ hT ?_).trans
      (finish_bound hlog hM.le hc ho.2 ht.2)
  intro m l r hm hm' hl' hr hv
  exact hin P m N l r h0 hm hm' hf.1 hu hl' hr hv

