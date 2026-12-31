import Conjectures.TriangleLogSaving.Gr06.FeesPair
import Conjectures.TriangleLogSaving.Gr06.BThinRows

-- Adapted from our GQ05 Ban, combining two sets of row conditions.
-- Adapted from our GL06 BanExtra. Uses the GL06 row sieve from our GR05 estimates and kamyururi's Gf05.
open Finset Filter Real
open scoped BigOperators Classical Topology
noncomputable section
namespace PairV
open Crown EngineV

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

private lemma pairedRow {N : ℕ} {v w : V} {x : ℕ} {i : Fin 7}
    (hv : okRow N v x i) (hw : okRow N w x i) :
    (∀ a ∈ gs v i ∪ gs w i, ∀ p ∈ (Y N).primesLE, ¬(p:ℤ) ∣ (x:ℤ)+a) ∧
    (∀ a ∈ fs v i ∪ fs w i, ((x:ℤ)+a).natAbs.Prime ∧ N ≤ ((x:ℤ)+a).natAbs) :=
  ⟨fun a ha => (mem_union.mp ha).elim (hv.1 a) (hw.1 a),
   fun a ha => (mem_union.mp ha).elim (hv.2 a) (hw.2 a)⟩

theorem banExtra (k : ℝ) (hk : 0 < k) : ∀ᶠ N : ℕ in atTop,
   ∀ (v w : V), RangeData N v → RangeData N w →
   H v + S v = H w + S w → D v = D w → S v ≠ S w → ∀ (j : Fin 4) (U : Finset ℕ),
   (∀ x ∈ U, okRow N v x (idx j) ∧ okRow N w x (idx j) ∧
      109*(N:ℤ) ≤ 10*(x:ℤ) ∧ 10*(x:ℤ) ≤ 114*(N:ℤ)) →
   k * N ≤ (U.card:ℝ) * root N ^ 20 →
   ∀ t : ℤ, (∀ x ∈ U, 0 < (x:ℤ)+t ∧ (x:ℤ)+t ≤ H v+S v ∧
     Real.sqrt (Real.log ((H v + S v : ℤ) : ℝ)) < Real.log ((x:ℤ)+t).toNat.minFac) →
     t ∈ more v (S w) := by
  have tr : Tendsto root atTop atTop := by
    exact Real.tendsto_sqrt_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have divT : Tendsto (fun N : ℕ => N/2) atTop atTop :=
    tendsto_atTop.2 fun b => (eventually_ge_atTop (2*b)).mono fun x hx => by omega
  have big := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<31/32)).comp tr
  filter_upwards [divT.eventually thinRows,divT.eventually (tr.eventually (eventually_ge_atTop 1)),
    big.eventually (eventually_gt_atTop (2^21/k))] with N hs hr hbig v w h hw sumEq dEq sn j U hu hsize t ht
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
  obtain ⟨_,_,h1,h2⟩ := hu x hx
  obtain ⟨h3,h4,_⟩ := ht x hx
  obtain ⟨hf,he,hg,hf4,hab,_⟩ := fees2 h hw sumEq dEq sn j
  have ht' : t ∉ gs v (idx j) ∪ gs w (idx j) := by
    have hwH := hw.hh
    rw [he,mem_insert,mem_insert]
    rintro (rfl | rfl | ht')
    · omega
    · omega
    · exact hnot ht'
  have hy : Y n ≤ Y N := Nat.floor_mono (exp_le_exp.mpr (sqrt_le_sqrt
    (log_le_log (by positivity) (by gcongr))))
  have bd := hs (fs v (idx j) ∪ fs w (idx j)) (insert t (gs v (idx j) ∪ gs w (idx j))) U (hf.trans (subset_insert _ _))
    (by rw [card_insert_of_notMem ht']; omega) (by
      intro a ha
      rcases mem_insert.mp ha with rfl|ha
      · rw [abs_le]; omega
      have := hab a ha
      omega) (by
      intro y hy'
      obtain ⟨hv,hw',_,hu'⟩ := hu y hy'
      obtain ⟨hg',hf'⟩ := pairedRow hv hw'
      refine ⟨by omega,?_,fun a ha => ⟨(hf' a ha).1,hnn.trans (hf' a ha).2⟩⟩
      intro a ha p hp
      rcases mem_insert.mp ha with rfl|ha
      · exact roughShift npos b (ht y hy').1 (ht y hy').2.2 p hp
      exact hg' a ha p (Nat.mem_primesLE.mpr
        ⟨(Nat.le_of_mem_primesLE hp).trans hy,Nat.prime_of_mem_primesLE hp⟩))
  have hc' : 21 ≤ (insert t (gs v (idx j) ∪ gs w (idx j))).card + (fs v (idx j) ∪ fs w (idx j)).card := by
    rw [card_insert_of_notMem ht']
    omega
  have cmp := compareRoot hn' hnn (by unfold n; omega)
  exact extraBudget hk (by positivity : 0 < (N:ℝ)) (Nat.cast_le.mpr hnn) (Nat.cast_nonneg U.card)
    hr cmp.1 cmp.2 hbig hc' hsize bd

private lemma armBound {N : ℕ} {v : V} (h : RangeData N v) {a : ℤ} (ha : a ∈ arms v) :
    -S v ≤ a := by
  obtain ⟨h1,h2,h3,h4⟩ := h.ds
  simp only [arms, mem_union, mem_image] at ha
  rcases ha with ⟨i,_,rfl⟩ | ⟨i,_,rfl⟩ <;> fin_cases i <;>
    simp [D] at * <;> omega

theorem rare (k : ℝ) (hk : 0 < k) : ∀ᶠ N : ℕ in atTop,
   ∀ (v w : V), RangeData N v → RangeData N w →
   H v + S v = H w + S w → D v = D w → S v ≠ S w → ∀ (j : Fin 4) (U : Finset ℕ),
   (∀ x ∈ U, okRow N v x (idx j) ∧ okRow N w x (idx j) ∧
      109*(N:ℤ) ≤ 10*(x:ℤ) ∧ 10*(x:ℤ) ≤ 114*(N:ℤ)) →
   k * N ≤ (U.card:ℝ) * root N ^ 20 →
   ∃ R ⊆ U, U.card ≤ 2*R.card ∧ ∀ x ∈ R, ∀ a ∈ arms v, ((x:ℤ)+a).toNat.Prime → a = D v j := by
  have tr : Tendsto root atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have big := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<31/32)).comp tr
  filter_upwards [thinRows,tr.eventually (eventually_ge_atTop 1),
    big.eventually (eventually_gt_atTop (2^21/(k/26)))] with N hs hr hbig v w h hw sumEq dEq sn j U hu hsize
  have hn := h.big
  have hN : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  obtain ⟨hf,he,hg,hf4,hab,hmem⟩ := fees2 h hw sumEq dEq sn j
  let A := (arms v).erase (D v j)
  let T := fun a : ℤ => U.filter fun x : ℕ => ((x:ℤ)+a).toNat.Prime
  have sub : arms v ⊆ gs v (idx j) ∪ gs w (idx j) := by
    rw [he]
    intro a ha
    simp only [more, rest, mem_insert]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ha)))))
  have small (a : ℤ) (ha : a ∈ A) : 26*(T a).card ≤ U.card := by
    obtain ⟨hne,ha'⟩ := mem_erase.mp ha
    have hnot := mt (hmem a ha').mp hne
    have bd := hs (insert a (fs v (idx j) ∪ fs w (idx j))) (gs v (idx j) ∪ gs w (idx j)) (T a)
      (insert_subset (sub ha') hf) (by omega) (fun b hb => by have := hab b hb; omega) (by
        intro x hx
        obtain ⟨hx',hp⟩ := mem_filter.mp hx
        obtain ⟨hv,hw',hx1,hx2⟩ := hu x hx'
        obtain ⟨hg',hf'⟩ := pairedRow hv hw'
        refine ⟨by omega,hg',?_⟩
        intro b hb
        rcases mem_insert.mp hb with rfl | hb
        · have := armBound h ha'
          have := h.ss
          rw [show ((x:ℤ)+b).natAbs = ((x:ℤ)+b).toNat by omega]
          exact ⟨hp,by omega⟩
        exact hf' b hb)
    rw [hg,card_insert_of_notMem hnot,hf4] at bd
    by_contra! hlt
    have lt : (U.card:ℝ) < 26*((T a).card:ℝ) := by exact_mod_cast hlt
    apply extraBudget (show 0 < k/26 by positivity) hN le_rfl (Nat.cast_nonneg (T a).card)
      hr le_rfl (by linarith) hbig (by decide : 21 ≤ 13+(7+1)) _ bd
    have := mul_le_mul_of_nonneg_right lt.le (by positivity : 0 ≤ root N ^ 20)
    linarith only [this,hsize]
  have cardA : A.card ≤ 13 := (card_le_card ((erase_subset _ _).trans sub)).trans hg.le
  have loss : 26*(A.biUnion T).card ≤ 13*U.card := by
    calc
      _ ≤ 26*(∑ a ∈ A, (T a).card) := Nat.mul_le_mul_left _ card_biUnion_le
      _ = ∑ a ∈ A, 26*(T a).card := Finset.mul_sum _ _ _
      _ ≤ ∑ _a ∈ A, U.card := sum_le_sum small
      _ ≤ _ := by simpa using Nat.mul_le_mul_right U.card cardA
  refine ⟨U \ A.biUnion T,sdiff_subset,?_,?_⟩
  · have := le_card_sdiff (t := U) (s := A.biUnion T)
    omega
  intro x hx a ha hp
  obtain ⟨hxu,hxa⟩ := mem_sdiff.mp hx
  by_contra hn'
  exact hxa (mem_biUnion.mpr ⟨a,mem_erase.mpr ⟨hn',ha⟩,mem_filter.mpr ⟨hxu,hp⟩⟩)

end PairV
