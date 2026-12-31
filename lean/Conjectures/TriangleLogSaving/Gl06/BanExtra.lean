import Conjectures.TriangleLogSaving.Gl06.Fees
import Conjectures.TriangleLogSaving.Gl06.ThinRows

-- Uses the GL06 row sieve from our GR05 estimates and kamyururi's Gf05.
open Finset Filter Real
open scoped BigOperators Classical Topology
noncomputable section
namespace SpanG
open Crown

private lemma compareRoot {n N : ℕ} (hn : 3 ≤ n) (hu : n ≤ N) (ht : N ≤ 3*n) :
    root n ≤ root N ∧ root N ≤ 2*root n := by
  have hp : 0 < n := by omega
  have hN : 0 < N := by omega
  have hr : 0 < (n:ℝ) := by positivity
  have hj : 0 ≤ log n := log_natCast_nonneg _
  unfold root level
  refine ⟨sqrt_le_sqrt (log_le_log hr (by exact_mod_cast hu)),?_⟩
  rw [sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  rw [mul_pow,sq_sqrt hj]
  calc
    _ ≤ log ((n:ℝ)*n) := log_le_log (by positivity) (by
      exact_mod_cast ht.trans (Nat.mul_le_mul_right n hn))
    _ ≤ _ := by rw [log_mul hr.ne' hr.ne']; linarith

private lemma extraBudget {k N n T R r : ℝ} {m : ℕ}
    (hk : 0 < k) (hn : 0 < N) (hu : n ≤ N) (ht : 0 ≤ T)
    (hr : 1 ≤ r) (hr' : r ≤ R) (hs : R ≤ 2*r)
    (hl : 2^22/k < R^(23/32:ℝ)) (hm : 22 ≤ m)
    (h1 : k*N ≤ T*(R^21*R^(1/4:ℝ))) (h2 : T*r^m ≤ n*r^(1/32:ℝ)) : False := by
  have hp : 0 < R := by linarith
  have hp' : 0 < r := by linarith
  have e : (R^21*R^(1/4:ℝ))*R^(23/32:ℝ)*R^(1/32:ℝ) = R^22 := by
    rw [mul_assoc, mul_assoc, ← rpow_add hp, ← rpow_add hp,
      show (1:ℝ)/4 + (23/32+1/32) = 1 by norm_num,rpow_one,pow_succ R 21]
  have aux : T*R^22 ≤ 2^22*(N*R^(1/32:ℝ)) := by
    calc
      _ ≤ T*(2*r)^22 := by gcongr
      _ = 2^22*(T*r^22) := by rw [mul_pow]; ring
      _ ≤ 2^22*(n*r^(1/32:ℝ)) := mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr hm) ht).trans h2) (by positivity)
      _ ≤ _ := by gcongr
  have le := mul_le_mul_of_nonneg_right h1
    (by positivity : 0 ≤ R^(23/32:ℝ)*R^(1/32:ℝ))
  rw [mul_assoc T,← mul_assoc (R^21*R^(1/4:ℝ)),e] at le
  have lt := mul_lt_mul_of_pos_right ((div_lt_iff₀ hk).mp hl)
    (by positivity : 0 < N*R^(1/32:ℝ))
  linarith only [le,lt,aux]

private lemma roughShift {n : ℕ} {x b : ℤ} (hn : 0 < n)
    (hb : 23*(n:ℤ) ≤ b) (hx : 0 < x)
    (hl : sqrt (log (b:ℝ)) < log x.toNat.minFac)
    (p : ℕ) (hp : p ∈ (Y n).primesLE) : ¬(p:ℤ) ∣ x := by
  intro hd
  have hpr := Nat.prime_of_mem_primesLE hp
  have hdiv : p ∣ x.toNat := by
    have e := Int.natAbs_dvd_natAbs.mpr hd
    rw [show x.toNat = x.natAbs by omega]
    simpa using e
  have hle := Nat.minFac_le_of_dvd hpr.two_le hdiv
  have hpp : 0 < x.toNat.minFac := Nat.minFac_pos _
  have h1 : (p:ℝ) ≤ exp (sqrt (log (23*(n:ℝ)))) :=
    (Nat.cast_le.mpr (Nat.le_of_mem_primesLE hp)).trans (Nat.floor_le (by positivity))
  have h2 : log p ≤ sqrt (log (23*(n:ℝ))) := (log_le_iff_le_exp (by
    exact_mod_cast hpr.pos)).mpr h1
  have hb' : 23*(n:ℝ) ≤ (b:ℝ) := by exact_mod_cast hb
  exact hl.not_ge ((log_le_log (by positivity) (by exact_mod_cast hle)).trans
    (h2.trans (sqrt_le_sqrt (log_le_log (by positivity) hb'))))

theorem banExtra (k : ℝ) (hk : 0 < k) : ∀ᶠ N : ℕ in atTop,
   ∀ (v : V), RangeData N v → ∀ (U : Finset ℕ),
   (∀ x ∈ U, okRow N v x 0 ∧ 109*(N:ℤ) ≤ 10*(x:ℤ) ∧ 10*(x:ℤ) ≤ 114*(N:ℤ)) →
   k * N ≤ (U.card:ℝ) * (root N ^ 21 * root N ^ (1/4:ℝ)) →
   ∀ t : ℤ, (∀ x ∈ U, 0 < (x:ℤ)+t ∧ (x:ℤ)+t ≤ H v+S v ∧
     Real.sqrt (Real.log ((H v + S v : ℤ) : ℝ)) < Real.log ((x:ℤ)+t).toNat.minFac) →
     t ∈ rest v := by
  have tr : Tendsto root atTop atTop := by
    exact Real.tendsto_sqrt_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have divT : Tendsto (fun N : ℕ => N/2) atTop atTop :=
    tendsto_atTop.2 fun b => (eventually_ge_atTop (2*b)).mono fun x hx => by omega
  have big := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<23/32)).comp tr
  filter_upwards [divT.eventually thinRows,divT.eventually (tr.eventually (eventually_ge_atTop 1)),
    big.eventually (eventually_gt_atTop (2^22/k))] with N hs hr hbig v h U hu hsize t ht
  by_contra hnot
  let n := N/2
  have hn := h.big
  have hh := h.hh
  have hss := h.ss
  have hn' : 3 ≤ n := by unfold n; omega
  have npos : 0 < n := by omega
  have np : 0 < N := by omega
  have hnn : n ≤ N := Nat.div_le_self _ _
  have b : 23*(n:ℤ) ≤ H v + S v := by unfold n; omega
  obtain ⟨x,hx⟩ : U.Nonempty := by
    by_contra he
    rw [not_nonempty_iff_eq_empty.mp he,card_empty,Nat.cast_zero,zero_mul] at hsize
    exact (by positivity : 0 < k*(N:ℝ)).not_ge hsize
  obtain ⟨_,h1,h2⟩ := hu x hx
  obtain ⟨h3,h4,_⟩ := ht x hx
  have ht' : t ∉ gs v 0 := by
    rw [gs_zero,mem_insert]
    exact fun hmem => hmem.elim (by omega) hnot
  obtain ⟨hf,hg,hab,hc⟩ := fees h 0
  have hy : Y n ≤ Y N := Nat.floor_mono (exp_le_exp.mpr (sqrt_le_sqrt
    (log_le_log (by positivity) (by gcongr))))
  have bd := hs (fs v 0) (insert t (gs v 0)) U (hf.trans (subset_insert _ _))
    (by rw [card_insert_of_notMem ht']; omega) (by
      intro a ha
      rcases mem_insert.mp ha with rfl|ha
      · rw [abs_le]; omega
      have := hab a ha
      omega) (by
      intro y hy'
      obtain ⟨⟨hg',hf'⟩,_,hu'⟩ := hu y hy'
      refine ⟨by omega,?_,fun a ha => ⟨(hf' a ha).1,hnn.trans (hf' a ha).2⟩⟩
      intro a ha p hp
      rcases mem_insert.mp ha with rfl|ha
      · exact roughShift npos b (ht y hy').1 (ht y hy').2.2 p hp
      exact hg' a ha p (Nat.mem_primesLE.mpr
        ⟨(Nat.le_of_mem_primesLE hp).trans hy,Nat.prime_of_mem_primesLE hp⟩))
  have hc' : 22 ≤ (insert t (gs v 0)).card + (fs v 0).card := by
    change 21 ≤ _ at hc
    rw [card_insert_of_notMem ht']
    omega
  have cmp := compareRoot hn' hnn (by unfold n; omega)
  exact extraBudget hk (by positivity : 0 < (N:ℝ)) (Nat.cast_le.mpr hnn) (Nat.cast_nonneg U.card)
    hr cmp.1 cmp.2 hbig hc' hsize bd

end SpanG
