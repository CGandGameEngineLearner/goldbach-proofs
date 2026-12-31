import Conjectures.TriangleLogSaving.Gq03.Board
import Conjectures.TriangleLogSaving.Gq03.BThinRows

-- Adapted from our GQ10 Ban and Fees, including the following prior credits.
-- Adapted from our private GL06 Fees for the first four groups.
-- Adapted from our GQ05 with original credits.
-- Adapted from our GL06 BanExtra. Uses the GL06 row sieve from our GR05 estimates and kamyururi's Gf05.
open Finset Filter Real
open scoped BigOperators Classical Topology
noncomputable section
namespace StarAP
open Crown EngineA

private lemma compareRoot {n N : ℕ} (hn : 25 ≤ n) (hu : n ≤ N) (ht : N ≤ 25*n) :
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
    (hl : 2^21/k < R^(31/32:ℝ)) (hm : 21 ≤ m)
    (h1 : k*N ≤ T*(R^20)) (h2 : T*r^m ≤ n*r^(1/32:ℝ)) : False := by
  have hp : 0 < R := by linarith
  have hp' : 0 < r := by linarith
  have e : (R^20)*R^(31/32:ℝ)*R^(1/32:ℝ) = R^21 := by
    rw [mul_assoc, ← rpow_add hp, show (31:ℝ)/32+1/32 = 1 by norm_num,
      rpow_one,pow_succ R 20]
  have aux : T*R^21 ≤ 2^21*(N*R^(1/32:ℝ)) := by
    calc
      _ ≤ T*(2*r)^21 := by gcongr
      _ = 2^21*(T*r^21) := by rw [mul_pow]; ring
      _ ≤ 2^21*(n*r^(1/32:ℝ)) := mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr hm) ht).trans h2) (by positivity)
      _ ≤ _ := by gcongr
  have le := mul_le_mul_of_nonneg_right h1
    (by positivity : 0 ≤ R^(31/32:ℝ)*R^(1/32:ℝ))
  rw [mul_assoc T,← mul_assoc (R^20),e] at le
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

private def tagB (v : V) : Fin 10 → ℤ :=
  ![-H v, S v, -S v, 0, D v 1, D v 2, D v 3, -D v 1, -D v 2, -D v 3]

private lemma cardB {N : ℕ} {v : V} (h : RangeData N v) :
    (insert (-H v) (rest v)).card = 10 := by
  have he : insert (-H v) (rest v) = univ.image (tagB v) := by
    ext a
    simp [rest,arms,Fin.exists_fin_succ,tagB, D]
    tauto
  have hi : Function.Injective (tagB v) := by
    have := h.ds
    have := h.hh
    have := h.ss
    intro a b
    fin_cases a <;> fin_cases b <;> simp [tagB] <;> omega
  rw [he,card_image_of_injective _ hi]
  simp

private lemma armB {N : ℕ} {v : V} (h : RangeData N v) {a : ℤ} (ha : a ∈ arms v) :
    -S v ≤ a ∧ a ≤ S v := by
  obtain ⟨h1,h2,h3,h4⟩ := h.ds
  simp only [arms, mem_union, mem_image] at ha
  rcases ha with ⟨i,_,rfl⟩ | ⟨i,_,rfl⟩ <;> fin_cases i <;>
    simp [D] at * <;> omega

private lemma rowsB {N : ℕ} {v : V} (h : RangeData N v) {x : ℕ} (hx : center N v x)
    (a : ℤ) (ha : a ∈ insert (-H v) (rest v)) :
    |a| ≤ 2*(N:ℤ) ∧ ((x:ℤ)+a).natAbs.Prime ∧ N/24 ≤ ((x:ℤ)+a).natAbs := by
  have := h.big
  have := h.hh
  have := h.ss
  obtain ⟨hr,_,_,hh,hp,hm,hd⟩ := hx
  rw [abs_le]
  simp only [rest,mem_insert] at ha
  rcases ha with rfl|rfl|rfl|ha
  · rw [show ((x:ℤ)+ -H v).natAbs = (H v-x).toNat by omega]
    exact ⟨by omega,hh,by omega⟩
  · rw [show ((x:ℤ)+S v).natAbs = ((x:ℤ)+S v).toNat by omega]
    exact ⟨by omega,hp,by omega⟩
  · rw [show ((x:ℤ)+ -S v).natAbs = ((x:ℤ)-S v).toNat by omega]
    exact ⟨by omega,hm,by omega⟩
  · have := armB h ha
    rw [show ((x:ℤ)+a).natAbs = ((x:ℤ)+a).toNat by omega]
    exact ⟨by omega,hd a ha,by omega⟩

private lemma smallB {n : ℕ} (hn : 25 ≤ n) (hl : 3 ≤ log n) : Y n < n := by
  have hp : (0:ℝ) < n := by positivity
  have hv : sqrt (log (23*(n:ℝ))) < log n := by
    rw [log_mul (by norm_num) hp.ne', sqrt_lt' (by linarith)]
    have h23 : log 23 ≤ log n := log_le_log (by norm_num) (by exact_mod_cast (show 23 ≤ n by omega))
    nlinarith
  have he := exp_lt_exp.mpr hv
  rw [exp_log hp] at he
  exact Nat.floor_lt (by positivity) |>.mpr he

theorem ban (c : ℝ) (hc : 0 < c) :
    ∀ᶠ N : ℕ in atTop, ∀ (v : V) (T : Finset ℕ), RangeData N v →
    (∀ x ∈ T, center N v x) → c*N ≤ T.card * (log N)^10 →
    ∀ b : ℤ, (∀ x ∈ T, 0 < (x:ℤ)+b ∧ (x:ℤ)+b ≤ H v+S v ∧
     Real.sqrt (Real.log ((H v + S v : ℤ) : ℝ)) < Real.log ((x:ℤ)+b).toNat.minFac) → b ∈ rest v := by
  have tl : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have tr : Tendsto root atTop atTop := Real.tendsto_sqrt_atTop.comp tl
  have divT : Tendsto (fun N : ℕ => N/24) atTop atTop :=
    tendsto_atTop.2 fun b => (eventually_ge_atTop (24*b)).mono fun x hx => by omega
  have big := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<31/32)).comp tr
  filter_upwards [divT.eventually thinRows,divT.eventually (tr.eventually (eventually_ge_atTop 1)),
    divT.eventually (tl.eventually (eventually_ge_atTop 3)),
    big.eventually (eventually_gt_atTop (2^21/c))] with N hs hr hl hbig v T h hu hsize b hb
  by_contra hnot
  let n := N/24
  have hn := h.big
  have hh := h.hh
  have hss := h.ss
  have hn' : 25 ≤ n := by unfold n; omega
  have npos : 0 < n := by omega
  have np : 0 < N := by omega
  have hnn : n ≤ N := Nat.div_le_self _ _
  have span : 23*(n:ℤ) ≤ H v + S v := by unfold n; omega
  obtain ⟨x,hx⟩ : T.Nonempty := by
    by_contra he
    rw [not_nonempty_iff_eq_empty.mp he,card_empty,Nat.cast_zero,zero_mul] at hsize
    exact (by positivity : 0 < c*(N:ℝ)).not_ge hsize
  have h1 := (hu x hx).1
  obtain ⟨h3,h4,_⟩ := hb x hx
  let F := insert (-H v) (rest v)
  have hf : F.card = 10 := cardB h
  have ht : b ∉ F := by
    unfold F
    rw [mem_insert]
    exact fun hmem => hmem.elim (by omega) hnot
  have hy : Y n < n := smallB hn' hl
  have bd := hs F (insert b F) T (subset_insert _ _)
    (by rw [card_insert_of_notMem ht]; omega) (by
      intro a ha
      rcases mem_insert.mp ha with rfl|ha
      · rw [abs_le]; omega
      have := (rowsB h (hu x hx) a ha).1
      omega) (by
      intro y hy'
      have hyx := (hu y hy').1
      refine ⟨by omega,?_,fun a ha => (rowsB h (hu y hy') a ha).2⟩
      intro a ha p hp
      rcases mem_insert.mp ha with rfl|ha
      · exact roughShift npos span (hb y hy').1 (hb y hy').2.2 p hp
      obtain ⟨hp',hnp⟩ := (rowsB h (hu y hy') a ha).2
      intro hd
      have hd' : p ∣ ((y:ℤ)+a).natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr hd
      have eq := (Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primesLE hp) hp').mp hd'
      exact ((Nat.le_of_mem_primesLE hp).trans_lt hy).not_ge (eq.symm ▸ hnp))
  have hc' : 21 ≤ (insert b F).card + F.card := by
    rw [card_insert_of_notMem ht]
    omega
  have cmp := compareRoot hn' hnn (by unfold n; omega)
  have he : root N ^ 20 = (log N)^10 := by
    rw [show 20 = 2*10 from rfl,pow_mul]
    unfold root level
    rw [sq_sqrt (log_natCast_nonneg _)]
  rw [← he] at hsize
  exact extraBudget hc (by positivity : 0 < (N:ℝ)) (Nat.cast_le.mpr hnn) (Nat.cast_nonneg T.card)
    hr cmp.1 cmp.2 hbig hc' hsize bd

end StarAP
