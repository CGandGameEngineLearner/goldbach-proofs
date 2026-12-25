import Mathlib

namespace Conjectures.Collatz.GridLabelChangesAux

open scoped BigOperators

private def TT (x : ℕ) : ℕ := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

private def Iter (k x : ℕ) : ℕ := Nat.rec (motive := fun _ => ℕ) x (fun _ y => TT y) k

private noncomputable def Cnt (n : ℕ) (p : ℕ → Prop) : ℕ :=
  (@Finset.filter ℕ p (fun i => Classical.propDecidable (p i)) (Finset.range n)).card

private def QOdd (h n : ℕ) : ℕ := ∑ i ∈ Finset.range h, (Iter i n % 2)

private def ESync (h l n : ℕ) : Prop := ∀ i : ℕ, i < l → Iter h (n + i) = Iter h n

private def SSync (h l n : ℕ) : Prop := ESync h l n ∧ ∀ i : ℕ, i < l → QOdd h (n + i) = QOdd h n

private noncomputable def BCount (h l : ℕ) : ℕ := Cnt (2 ^ h) (fun n => ¬ SSync h l n)

private def Reach (x t : ℕ) : Prop := ∃ k : ℕ, Iter k x = t

private noncomputable def FInd (t n : ℕ) : ℝ :=
  @ite ℝ (Reach n t) (Classical.propDecidable (Reach n t)) 1 0

private noncomputable def VCount (t U : ℕ) : ℕ := Cnt (5 * U) (fun i => FInd t (U + i + 1) ≠ FInd t (U + i))

private noncomputable def WCount (h l a m : ℕ) : ℕ := Cnt m (fun j => ¬ ESync h l (a + j))

private lemma Iter_add (a b x : ℕ) : Iter (a + b) x = Iter a (Iter b x) := by
  induction a with
  | zero => simp [Iter]
  | succ a ih =>
    have h : a + 1 + b = (a + b) + 1 := by omega
    rw [h]
    change TT (Iter (a + b) x) = TT (Iter a (Iter b x))
    rw [ih]

private lemma QOdd_succ (j n : ℕ) : QOdd (j + 1) n = QOdd j n + Iter j n % 2 := by
  simp [QOdd, Finset.sum_range_succ]

private lemma Tshift (x r w : ℕ) :
    TT (x + 2 * (w * 3 ^ r)) = TT x + w * 3 ^ (r + x % 2) := by
  have hpar : (x + 2 * (w * 3 ^ r)) % 2 = x % 2 := by
    rw [Nat.add_mul_mod_self_left]
  by_cases h0 : x % 2 = 0
  · have hpar0 : (x + 2 * (w * 3 ^ r)) % 2 = 0 := by rw [hpar, h0]
    have hdiv : (x + 2 * (w * 3 ^ r)) / 2 = x / 2 + w * 3 ^ r := by
      rw [Nat.add_mul_div_left _ _ (by norm_num : 0 < 2)]
    dsimp [TT]
    rw [if_pos hpar0, if_pos h0, hdiv, h0]
    simp
  · have h1 : x % 2 = 1 := by omega
    have hpar1 : (x + 2 * (w * 3 ^ r)) % 2 ≠ 0 := by rw [hpar, h1]; omega
    have hdiv : (3 * (x + 2 * (w * 3 ^ r)) + 1) / 2 =
        (3 * x + 1) / 2 + 3 * (w * 3 ^ r) := by
      have harg : 3 * (x + 2 * (w * 3 ^ r)) + 1 =
          (3 * x + 1) + 2 * (3 * (w * 3 ^ r)) := by ring
      rw [harg, Nat.add_mul_div_left _ _ (by norm_num : 0 < 2)]
    dsimp [TT]
    rw [if_neg hpar1, if_neg (by omega : ¬ x % 2 = 0), hdiv, h1, pow_succ]
    ring

private lemma Trans : ∀ j n w : ℕ,
    QOdd j (n + w * 2 ^ j) = QOdd j n ∧
      Iter j (n + w * 2 ^ j) = Iter j n + w * 3 ^ (QOdd j n) := by
  intro j
  induction j with
  | zero =>
      intro n w
      simp [QOdd, Iter]
  | succ j ih =>
      intro n w
      have harg : n + w * 2 ^ (j + 1) = n + (2 * w) * 2 ^ j := by
        rw [pow_succ]; ring
      have hih := ih n (2 * w)
      have hqx : QOdd j (n + w * 2 ^ (j + 1)) = QOdd j n := by
        rw [harg]
        exact hih.1
      let x0 : ℕ := Iter j n
      let r0 : ℕ := QOdd j n
      let y0 : ℕ := w * 3 ^ r0
      have hTx : Iter j (n + w * 2 ^ (j + 1)) = x0 + 2 * y0 := by
        rw [harg, hih.2]
        dsimp [x0, y0, r0]
        ring
      have hparity : (Iter j (n + w * 2 ^ (j + 1))) % 2 = x0 % 2 := by
        rw [hTx, Nat.add_mul_mod_self_left]
      constructor
      · rw [QOdd_succ, QOdd_succ, hqx, hparity]
      · rw [show Iter (j + 1) (n + w * 2 ^ (j + 1)) = TT (Iter j (n + w * 2 ^ (j + 1))) from rfl,
          show Iter (j + 1) n = TT (Iter j n) from rfl, hTx]
        have hts := Tshift x0 r0 w
        dsimp [x0, r0, y0] at hts
        calc
          TT (Iter j n + 2 * (w * 3 ^ QOdd j n)) =
              TT (Iter j n) + w * 3 ^ (QOdd j n + Iter j n % 2) := hts
          _ = TT (Iter j n) + w * 3 ^ (QOdd (j + 1) n) := by rw [QOdd_succ]

private lemma Step_le (x : ℕ) : x ≤ 2 * TT x := by
  have hdm := Nat.div_add_mod x 2
  by_cases h : x % 2 = 0
  · rw [TT, if_pos h]; omega
  · have hodd : x % 2 = 1 := by omega
    have h3 : (3 * x + 1) % 2 = 0 := by omega
    have hdm3 := Nat.div_add_mod (3 * x + 1) 2
    rw [TT, if_neg h]
    omega

private lemma Le_growth (x j : ℕ) : x ≤ 2 ^ j * Iter j x := by
  induction j generalizing x with
  | zero => simp [Iter]
  | succ j ih =>
      have h1 : x ≤ 2 ^ j * Iter j x := ih x
      have h2 : Iter j x ≤ 2 * Iter (j + 1) x := Step_le (Iter j x)
      calc x ≤ 2 ^ j * Iter j x := h1
        _ ≤ 2 ^ j * (2 * Iter (j + 1) x) := Nat.mul_le_mul_left _ h2
        _ = 2 ^ (j + 1) * Iter (j + 1) x := by rw [pow_succ]; ring

private lemma Reach_sync (t U h n : ℕ) (hno : t * 2 ^ h < U) (hn : U ≤ n) :
    Reach n t ↔ Reach (Iter h n) t := by
  constructor
  · rintro ⟨k, hk⟩
    by_cases hkh : k ≤ h
    · exfalso
      have hg := Le_growth n k
      rw [hk] at hg
      have hp : 2 ^ k * t ≤ 2 ^ h * t :=
        Nat.mul_le_mul_right t (Nat.pow_le_pow_right (by norm_num) hkh)
      have hsym : 2 ^ h * t = t * 2 ^ h := Nat.mul_comm _ _
      omega
    · have hkge : h < k := by omega
      refine ⟨k - h, ?_⟩
      have hk' : k = h + (k - h) := by omega
      have hcomm : Iter (k - h) (Iter h n) = Iter h (Iter (k - h) n) := by
        calc Iter (k - h) (Iter h n) = Iter ((k - h) + h) n := (Iter_add _ _ _).symm
          _ = Iter (h + (k - h)) n := by rw [Nat.add_comm (k - h) h]
          _ = Iter h (Iter (k - h) n) := Iter_add _ _ _
      rw [hcomm, ← Iter_add, ← hk', hk]
  · rintro ⟨r, hr⟩
    refine ⟨r + h, ?_⟩
    rw [Iter_add, hr]

private lemma FInd_eq_of_ESync (t U h n : ℕ) (hno : t * 2 ^ h < U) (hn : U ≤ n)
    (hE : Iter h (n + 1) = Iter h n) : FInd t (n + 1) = FInd t n := by
  have h1 : Reach (n + 1) t ↔ Reach (Iter h (n + 1)) t :=
    Reach_sync t U h (n + 1) hno (by omega)
  have h2 : Reach n t ↔ Reach (Iter h n) t := Reach_sync t U h n hno hn
  by_cases h : Reach n t
  · have h' : Reach (n + 1) t := by
      rw [h1, hE]
      exact h2.mp h
    simp only [FInd, if_pos h, if_pos h']
  · have h' : ¬ Reach (n + 1) t := by
      intro hr
      rw [h1, hE] at hr
      exact h (h2.mpr hr)
    simp only [FInd, if_neg h, if_neg h']

private lemma V_le_W (t U h : ℕ) (hno : t * 2 ^ h < U) :
    VCount t U ≤ WCount h 2 U (5 * U) := by
  have hsub : ∀ i, i < 5 * U →
      (FInd t (U + i + 1) ≠ FInd t (U + i)) → ¬ ESync h 2 (U + i) := by
    intro i hi hdiff hE
    have hstep : Iter h (U + i + 1) = Iter h (U + i) := by
      have h1 := hE 1 (by norm_num : (1 : ℕ) < 2)
      simpa using h1
    exact hdiff (FInd_eq_of_ESync t U h (U + i) hno (by omega) hstep)
  unfold VCount WCount Cnt
  apply Finset.card_le_card
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
  exact ⟨hi.1, hsub i hi.1 hi.2⟩

private lemma Sync_lift (h l r w : ℕ) (hS : SSync h l r) :
    ESync h l (r + w * 2 ^ h) := by
  intro i hi
  rcases hS with ⟨hE, hQ⟩
  calc
    Iter h ((r + w * 2 ^ h) + i) = Iter h ((r + i) + w * 2 ^ h) := by
      rw [show (r + w * 2 ^ h) + i = (r + i) + w * 2 ^ h by ring]
    _ = Iter h (r + i) + w * 3 ^ QOdd h (r + i) := (Trans h (r + i) w).2
    _ = Iter h r + w * 3 ^ QOdd h r := by rw [hE i hi, hQ i hi]
    _ = Iter h (r + w * 2 ^ h) := (Trans h r w).2.symm

private lemma WCount_bound (h l a m : ℕ) :
    WCount h l a m ≤ (m / 2 ^ h + 2) * BCount h l := by
  classical
  let P : ℕ := 2 ^ h
  have hP : 0 < P := by dsimp [P]; positivity
  let d : ℕ := m / P
  let Full : Finset ℕ := Finset.Ico a (a + m)
  let Fail : Finset ℕ := Full.filter (fun x => ¬ ESync h l x)
  let Bad : Finset ℕ := (Finset.range P).filter (fun r => ¬ SSync h l r)
  have hW : WCount h l a m = Fail.card := by
    dsimp [WCount, Fail, Full, Cnt]
    rw [Finset.filter_congr_decidable (s := Finset.range m)
      (p := fun j => ¬ ESync h l (a + j))]
    refine Finset.card_nbij (fun j : ℕ => a + j) ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hj
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico]
      dsimp only
      exact ⟨⟨by omega, by omega⟩, hj.2⟩
    · intro x hx y hy hxy
      dsimp at hxy
      omega
    · intro x hx
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at hx
      refine ⟨x - a, ?_, ?_⟩
      · rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
        constructor
        · omega
        · have hxeq : a + (x - a) = x := by omega
          simpa [hxeq] using hx.2
      · change a + (x - a) = x
        omega
  have hB : BCount h l = Bad.card := by
    dsimp [BCount, Bad, Cnt, P]
    rw [Finset.filter_congr_decidable (s := Finset.range (2 ^ h))
      (p := fun n => ¬ SSync h l n)]
  have hmaps : Set.MapsTo (fun x : ℕ => x % P) ↑Fail ↑Bad := by
    intro x hx
    have hxFail : x ∈ Fail := hx
    dsimp [Fail, Full] at hxFail
    rw [Finset.mem_filter] at hxFail
    have hfail : ¬ ESync h l x := hxFail.2
    change x % P ∈ Bad
    dsimp [Bad]
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨Nat.mod_lt x hP, ?_⟩
    intro hS
    let w := x / P
    have hrepr : x = (x % P) + w * P := by
      dsimp [w]
      calc
        x = x % P + P * (x / P) := (Nat.mod_add_div x P).symm
        _ = (x % P) + (x / P) * P := by rw [mul_comm]
    have hEx := Sync_lift h l (x % P) w hS
    apply hfail
    rw [hrepr]
    exact hEx
  have hfiber_le : ∀ r ∈ Bad, (Fail.filter (fun x => x % P = r)).card ≤ d + 2 := by
    intro r hr
    have hsub : Fail.filter (fun x => x % P = r) ⊆ Full.filter (fun x => x % P = r) := by
      intro x hx
      simp only [Finset.mem_filter] at hx
      have hxFail : x ∈ Fail := hx.1
      simp only [Fail, Full, Finset.mem_filter] at hxFail
      simp only [Finset.mem_filter]
      exact ⟨hxFail.1, hx.2⟩
    refine le_trans (Finset.card_le_card hsub) ?_
    let F : Finset ℕ := Full.filter (fun x => x % P = r)
    have hinj : Set.InjOn (fun x : ℕ => x / P) ↑F := by
      intro x hx y hy hxy
      have hxF : x ∈ F := hx
      have hyF : y ∈ F := hy
      simp only [F, Finset.mem_coe, Finset.mem_filter] at hxF hyF
      have hxmod : x % P = r := hxF.2
      have hymod : y % P = r := hyF.2
      have hxrepr : P * (x / P) + x % P = x := Nat.div_add_mod x P
      have hyrepr : P * (y / P) + y % P = y := Nat.div_add_mod y P
      have hxy' : x / P = y / P := hxy
      rw [hxy'] at hxrepr
      rw [hxmod] at hxrepr
      rw [hymod] at hyrepr
      exact hxrepr.symm.trans hyrepr
    have himg : F.image (fun x => x / P) ⊆ Finset.Ico (a / P) (a / P + d + 2) := by
      intro w hw
      rcases Finset.mem_image.mp hw with ⟨x, hxF, rfl⟩
      have hxF' := hxF
      simp only [F, Finset.mem_filter] at hxF'
      have hxFull : x ∈ Full := hxF'.1
      simp only [Full, Finset.mem_Ico] at hxFull
      rw [Finset.mem_Ico]
      constructor
      · exact Nat.div_le_div_right hxFull.1
      · have hm1 : x ≤ a + m - 1 := by omega
        have h1 : x / P ≤ (a + m - 1) / P := Nat.div_le_div_right hm1
        have h2 : (a + m - 1) / P ≤ (a + m) / P := Nat.div_le_div_right (by omega)
        have h3 : (a + m) / P ≤ a / P + m / P + 1 := Nat.add_div_le_div_add_div_add_one a m P
        omega
    have hcard_img : (F.image (fun x => x / P)).card = F.card :=
      Finset.card_image_of_injOn hinj
    have hle := Finset.card_le_card himg
    have hIco : (Finset.Ico (a / P) (a / P + d + 2)).card = d + 2 := by
      rw [Nat.card_Ico]
      have hre : a / P + d + 2 = a / P + (d + 2) := by omega
      rw [hre, Nat.add_sub_cancel_left]
    calc F.card = (F.image (fun x => x / P)).card := hcard_img.symm
      _ ≤ (Finset.Ico (a / P) (a / P + d + 2)).card := hle
      _ = d + 2 := hIco
  have hFail_sum := Finset.card_eq_sum_card_fiberwise
    (f := fun x : ℕ => x % P) (s := Fail) (t := Bad) hmaps
  rw [hW, hFail_sum]
  calc ∑ r ∈ Bad, (Fail.filter (fun x => x % P = r)).card
      ≤ ∑ r ∈ Bad, (d + 2) := Finset.sum_le_sum hfiber_le
    _ = Bad.card * (d + 2) := by rw [Finset.sum_const, smul_eq_mul]
    _ = (m / 2 ^ h + 2) * BCount h l := by
        rw [hB]
        dsimp [d, P]
        rw [mul_comm]


end Conjectures.Collatz.GridLabelChangesAux

open Conjectures.Collatz.GridLabelChangesAux

private lemma caseA_arith (C V U M S L : ℝ) (hC : 0 < C) (hU : 0 < U)
    (hS : 0 < S) (hV0 : 0 ≤ V) (hL0 : 0 ≤ L)
    (hV : V + 1 ≤ C * (5 * U + 2 * M) / S + 1)
    (hL : L ≤ 2 * S) (hM : M ≤ U) (hSle : S ≤ U) :
    (V + 1) * L ≤ (16 * C + 16) * U := by
  have h1 : (V + 1) * L ≤ (V + 1) * (2 * S) :=
    mul_le_mul_of_nonneg_left hL (by linarith)
  have h2 : (V + 1) * (2 * S) ≤ (C * (5 * U + 2 * M) / S + 1) * (2 * S) :=
    mul_le_mul_of_nonneg_right hV (by positivity)
  have h3 : (C * (5 * U + 2 * M) / S + 1) * (2 * S) = 2 * C * (5 * U + 2 * M) + 2 * S := by
    field_simp [hS.ne']
  have h4 : 2 * C * (5 * U + 2 * M) + 2 * S ≤ 2 * C * (5 * U + 2 * U) + 2 * U := by
    have hMM : 5 * U + 2 * M ≤ 5 * U + 2 * U := by linarith
    have hcm : 2 * C * (5 * U + 2 * M) ≤ 2 * C * (5 * U + 2 * U) :=
      mul_le_mul_of_nonneg_left hMM (by positivity)
    linarith
  have h5 : 2 * C * (5 * U + 2 * U) + 2 * U ≤ (16 * C + 16) * U := by
    have hCU : 0 ≤ C * U := by positivity
    have e1 : 2 * C * (5 * U + 2 * U) + 2 * U = 14 * (C * U) + 2 * U := by ring
    have e2 : (16 * C + 16) * U = 16 * (C * U) + 16 * U := by ring
    rw [e1, e2]
    linarith
  linarith

private lemma caseB_arith (C V U L : ℝ) (hC : 0 < C) (hU1 : 1 ≤ U)
    (hV : V ≤ 5 * U) (hL0 : 0 ≤ L) (hL : L ≤ 2) :
    (V + 1) * L ≤ (16 * C + 16) * U := by
  have h1 : V + 1 ≤ 5 * U + 1 := by linarith
  have h2 : (V + 1) * L ≤ (5 * U + 1) * 2 :=
    mul_le_mul h1 hL hL0 (by positivity)
  have h3 : (5 * U + 1) * 2 ≤ (16 * C + 16) * U := by
    have hCU : 0 ≤ C * U := by positivity
    have e1 : (5 * U + 1) * 2 = 10 * U + 2 := by ring
    have e2 : (16 * C + 16) * U = 16 * (C * U) + 16 * U := by ring
    rw [e1, e2]
    linarith
  linarith

theorem Conjectures.Collatz.GridLabelChanges : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let cnt : ℕ → (ℕ → Prop) → ℕ := fun n p => (@Finset.filter ℕ p (fun i => Classical.propDecidable (p i)) (Finset.range n)).card; let q : ℕ → ℕ → ℕ := fun h n => ∑ i ∈ Finset.range h, (Tn i n % 2); let E : ℕ → ℕ → ℕ → Prop := fun h l n => ∀ i : ℕ, i < l → Tn h (n + i) = Tn h n; let S : ℕ → ℕ → ℕ → Prop := fun h l n => E h l n ∧ ∀ i : ℕ, i < l → q h (n + i) = q h n; let B : ℕ → ℕ → ℕ := fun h l => cnt (2 ^ h) (fun n => ¬ S h l n); let R : ℕ → ℕ → Prop := fun x t => ∃ k : ℕ, Tn k x = t; let f : ℕ → ℕ → ℝ := fun t n => if R n t then 1 else 0; let V : ℕ → ℕ → ℕ := fun t U => cnt (5 * U) (fun i => f t (U + i + 1) ≠ f t (U + i)); (∃ C : ℝ, 0 < C ∧ ∀ h : ℕ, 0 < h → (B h 2 : ℝ) * Real.sqrt h ≤ C * (2 : ℝ) ^ h) → ∃ D : ℝ, 0 < D ∧ ∀ t U : ℕ, 0 < t → t < U → ((V t U : ℝ) + 1) * Real.sqrt (Real.log ((U : ℝ) / t)) ≤ D * U)) := by
  classical
  dsimp only
  change (∃ C : ℝ, 0 < C ∧ ∀ h : ℕ, 0 < h →
      (BCount h 2 : ℝ) * Real.sqrt h ≤ C * (2 : ℝ) ^ h) →
    ∃ D : ℝ, 0 < D ∧ ∀ t U : ℕ, 0 < t → t < U →
      ((VCount t U : ℝ) + 1) * Real.sqrt (Real.log ((U : ℝ) / t)) ≤ D * U
  intro hC
  obtain ⟨C, hCpos, hCbound⟩ := hC
  refine ⟨16 * C + 16, by linarith, ?_⟩
  intro t U ht hU
  have htR : (0:ℝ) < (t:ℝ) := by exact_mod_cast ht
  have hUtR : (t:ℝ) < (U:ℝ) := by exact_mod_cast hU
  have hUpos : (0:ℝ) < (U:ℝ) := lt_trans htR hUtR
  have hU1 : (1:ℝ) ≤ (U:ℝ) := by
    have h1 : 1 ≤ U := by omega
    exact_mod_cast h1
  have hlog2pos : (0:ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2le1 : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
    linarith
  by_cases h4 : 4 * t ≤ U
  · have h4R : (4:ℝ) * (t:ℝ) ≤ (U:ℝ) := by
      have hh : ((4 * t : ℕ) : ℝ) ≤ (U : ℝ) := Nat.cast_le.mpr h4
      simpa [Nat.cast_mul] using hh
    let X : ℝ := (U:ℝ) / (t:ℝ)
    have hXpos : 0 < X := by dsimp [X]; positivity
    have hX4 : (4:ℝ) ≤ X := (le_div_iff₀ htR).mpr h4R
    have hlogXpos : 0 < Real.log X := Real.log_pos (by linarith)
    let s : ℝ := Real.log X / Real.log 2
    let h : ℕ := ⌊s / 2⌋₊
    have hlogX_eq : Real.log X = s * Real.log 2 := by
      dsimp [s]
      rw [div_mul_cancel₀ _ hlog2pos.ne']
    have hs2 : 2 ≤ s := by
      have h1 : Real.log 4 ≤ Real.log X := Real.log_le_log (by norm_num) hX4
      have h2 : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
        norm_num
      rw [show s = Real.log X / Real.log 2 from rfl, le_div_iff₀ hlog2pos]
      calc 2 * Real.log 2 = Real.log 4 := h2.symm
        _ ≤ Real.log X := h1
    have hh1 : 1 ≤ h := by
      dsimp [h]
      apply Nat.le_floor
      linarith
    have hhpos : 0 < h := by omega
    have hfloor_le : (h : ℝ) ≤ s / 2 := Nat.floor_le (by linarith)
    have hfloor_lt : s / 2 < (h : ℝ) + 1 := Nat.lt_floor_add_one (s / 2)
    have h2h : ((2 * h : ℕ) : ℝ) ≤ s := by
      push_cast
      linarith
    have hpow2h : (2:ℝ) ^ (2 * h) ≤ X := by
      have hlogle : ((2 * h : ℕ) : ℝ) * Real.log 2 ≤ Real.log X := by
        rw [hlogX_eq]
        have h := mul_le_mul_of_nonneg_right h2h hlog2pos.le
        linarith
      calc (2:ℝ) ^ (2 * h) = Real.exp (((2 * h : ℕ) : ℝ) * Real.log 2) := by
              rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0:ℝ) < 2)]
           _ ≤ Real.exp (Real.log X) := Real.exp_le_exp.mpr hlogle
           _ = X := Real.exp_log hXpos
    have hpow_sq : (((2 ^ h : ℕ)) : ℝ) ^ 2 ≤ X := by
      have heq : (2:ℝ) ^ (2 * h) = (((2 ^ h : ℕ)) : ℝ) ^ 2 := by
        rw [Nat.cast_pow, Nat.cast_ofNat]
        rw [show 2 * h = h + h by ring, pow_add]
        ring
      rwa [heq] at hpow2h
    have ha1 : (1:ℝ) ≤ ((2 ^ h : ℕ) : ℝ) := by
      have hpos : 0 < 2 ^ h := by positivity
      have h1 : 1 ≤ 2 ^ h := by omega
      exact_mod_cast h1
    have ht2h : (t : ℝ) * ((2 ^ h : ℕ) : ℝ) < (U : ℝ) := by
      have hmult : (t : ℝ) * (((2 ^ h : ℕ) : ℝ)) ^ 2 ≤ (U : ℝ) := by
        have h := (le_div_iff₀ htR).mp hpow_sq
        linarith
      by_contra hcon
      push_neg at hcon
      have hmul1 : (U:ℝ) * (U:ℝ) ≤ (U:ℝ) * ((t:ℝ) * ((2^h:ℕ):ℝ)) :=
        mul_le_mul_of_nonneg_left hcon hUpos.le
      have hmul2 : (U:ℝ) * ((t:ℝ) * ((2^h:ℕ):ℝ)) ≤ ((t:ℝ) * ((2^h:ℕ):ℝ)) * ((t:ℝ) * ((2^h:ℕ):ℝ)) :=
        mul_le_mul_of_nonneg_right hcon (by positivity)
      have hsq : (U:ℝ)^2 ≤ ((t:ℝ) * ((2^h:ℕ):ℝ))^2 := by
        have e1 : (U:ℝ) * (U:ℝ) = (U:ℝ)^2 := by ring
        have e2 : ((t:ℝ) * ((2^h:ℕ):ℝ)) * ((t:ℝ) * ((2^h:ℕ):ℝ)) = ((t:ℝ) * ((2^h:ℕ):ℝ))^2 := by ring
        linarith
      have hexp : ((t:ℝ) * ((2^h:ℕ):ℝ))^2 = (t:ℝ) * ((t:ℝ) * (((2^h:ℕ):ℝ))^2) := by ring
      have hlt : (t:ℝ) * (U:ℝ) < (U:ℝ)^2 := by nlinarith [htR, hUtR, hUpos]
      have hmt : (t:ℝ) * ((t:ℝ) * (((2^h:ℕ):ℝ))^2) ≤ (t:ℝ) * (U:ℝ) :=
        mul_le_mul_of_nonneg_left hmult htR.le
      linarith
    have hpow_le_U : (2:ℝ)^h ≤ (U : ℝ) := by
      have ha2 : ((2 ^ h : ℕ) : ℝ) ≤ (((2 ^ h : ℕ) : ℝ))^2 := by nlinarith [ha1]
      have hXleU : X ≤ (U:ℝ) := by
        dsimp [X]
        rw [div_le_iff₀ htR]
        have ht1 : (1:ℝ) ≤ (t:ℝ) := by exact_mod_cast ht
        have hm := mul_le_mul_of_nonneg_left ht1 hUpos.le
        linarith
      have hfin : ((2 ^ h : ℕ) : ℝ) ≤ (U : ℝ) := by linarith
      simpa using hfin
    have hlogX_le : Real.log X ≤ 4 * (h:ℝ) := by
      have hh1R : (1:ℝ) ≤ (h:ℝ) := by exact_mod_cast hh1
      have hs_le : s ≤ 4 * (h:ℝ) := by nlinarith [hfloor_lt, hfloor_le, hh1R]
      calc Real.log X = s * Real.log 2 := hlogX_eq
        _ ≤ (4 * (h:ℝ)) * Real.log 2 := mul_le_mul_of_nonneg_right hs_le hlog2pos.le
        _ ≤ 4 * (h:ℝ) := by
            have hnh : (0:ℝ) ≤ 4 * (h:ℝ) := by positivity
            nlinarith [hlog2le1]
    have hsqrt_log : Real.sqrt (Real.log X) ≤ 2 * Real.sqrt (h:ℝ) := by
      have hsqrt4 : Real.sqrt (4 * (h:ℝ)) = 2 * Real.sqrt (h:ℝ) := by
        rw [show (4:ℝ) = 2 ^ 2 by norm_num]
        rw [Real.sqrt_mul (by positivity : (0:ℝ) ≤ 2 ^ 2) (h:ℝ)]
        rw [Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]
      calc Real.sqrt (Real.log X) ≤ Real.sqrt (4 * (h:ℝ)) := Real.sqrt_le_sqrt hlogX_le
        _ = 2 * Real.sqrt (h:ℝ) := hsqrt4
    have hsqrt_pos : 0 < Real.sqrt (h:ℝ) := by
      apply Real.sqrt_pos.mpr
      exact_mod_cast hhpos
    have hB_bound : (BCount h 2 : ℝ) ≤ C * (2:ℝ)^h / Real.sqrt (h:ℝ) := by
      have hb := hCbound h hhpos
      rw [le_div_iff₀ hsqrt_pos]
      exact hb
    have ht2h_nat : t * 2 ^ h < U := by
      have h' : ((t * 2 ^ h : ℕ) : ℝ) < (U : ℝ) := by
        have h2 : ((t * 2 ^ h : ℕ) : ℝ) = (t : ℝ) * ((2 ^ h : ℕ) : ℝ) := by
          rw [Nat.cast_mul]
        rw [h2]
        exact ht2h
      exact_mod_cast h'
    have hVle : VCount t U ≤ WCount h 2 U (5 * U) := V_le_W t U h ht2h_nat
    have hWle : WCount h 2 U (5 * U) ≤ (5 * U / 2 ^ h + 2) * BCount h 2 :=
      WCount_bound h 2 U (5 * U)
    have hVnat : VCount t U ≤ (5 * U / 2 ^ h + 2) * BCount h 2 := le_trans hVle hWle
    have hV1 : (VCount t U : ℝ) ≤ (((5 * U / 2 ^ h + 2 : ℕ)) : ℝ) * (BCount h 2 : ℝ) := by
      exact_mod_cast hVnat
    have hMpos : (0:ℝ) < (2:ℝ)^h := by positivity
    have hd_le : (((5 * U / 2 ^ h : ℕ)) : ℝ) ≤ (5 * (U:ℝ)) / (2:ℝ)^h := by
      have h := Nat.cast_div_le (α := ℝ) (m := 5 * U) (n := 2 ^ h)
      push_cast at h
      exact h
    have hstep2 : (((5 * U / 2 ^ h + 2 : ℕ)) : ℝ) ≤ 5 * (U:ℝ) / (2:ℝ)^h + 2 := by
      push_cast
      linarith [hd_le]
    have hstep3 : (((5 * U / 2 ^ h + 2 : ℕ)) : ℝ) * (C * (2:ℝ)^h / Real.sqrt (h:ℝ)) ≤
        (5 * (U:ℝ) / (2:ℝ)^h + 2) * (C * (2:ℝ)^h / Real.sqrt (h:ℝ)) := by
      apply mul_le_mul_of_nonneg_right hstep2
      positivity
    have hstep4 : (5 * (U:ℝ) / (2:ℝ)^h + 2) * (C * (2:ℝ)^h / Real.sqrt (h:ℝ)) =
        C * (5 * (U:ℝ) + 2 * (2:ℝ)^h) / Real.sqrt (h:ℝ) := by
      have hMne : (2:ℝ)^h ≠ 0 := hMpos.ne'
      have hsne : Real.sqrt (h:ℝ) ≠ 0 := hsqrt_pos.ne'
      field_simp [hMne, hsne] <;> ring
    have hV_bound : (VCount t U : ℝ) ≤ C * (5 * (U:ℝ) + 2 * (2:ℝ)^h) / Real.sqrt (h:ℝ) := by
      have hnn : (0:ℝ) ≤ (((5 * U / 2 ^ h + 2 : ℕ)) : ℝ) := Nat.cast_nonneg _
      calc (VCount t U : ℝ)
          ≤ (((5 * U / 2 ^ h + 2 : ℕ)) : ℝ) * (BCount h 2 : ℝ) := hV1
        _ ≤ (((5 * U / 2 ^ h + 2 : ℕ)) : ℝ) * (C * (2:ℝ)^h / Real.sqrt (h:ℝ)) :=
            mul_le_mul_of_nonneg_left hB_bound hnn
        _ ≤ (5 * (U:ℝ) / (2:ℝ)^h + 2) * (C * (2:ℝ)^h / Real.sqrt (h:ℝ)) := hstep3
        _ = C * (5 * (U:ℝ) + 2 * (2:ℝ)^h) / Real.sqrt (h:ℝ) := hstep4
    have hh_le_U : (h : ℝ) ≤ (U : ℝ) := by
      have hlog2_ge : (1:ℝ) ≤ 2 * Real.log 2 := by
        have h := Real.log_two_gt_d9
        linarith
      have hs2' : s / 2 = Real.log X / (2 * Real.log 2) := by
        dsimp [s]
        field_simp
      have h2 : Real.log X / (2 * Real.log 2) ≤ Real.log X := by
        rw [div_le_iff₀ (by positivity : (0:ℝ) < 2 * Real.log 2)]
        nlinarith [hlogXpos, hlog2_ge]
      have h3 : Real.log X ≤ X := Real.log_le_self hXpos.le
      have hXleU : X ≤ (U:ℝ) := by
        dsimp [X]
        rw [div_le_iff₀ htR]
        have ht1 : (1:ℝ) ≤ (t:ℝ) := by exact_mod_cast ht
        have hm := mul_le_mul_of_nonneg_left ht1 hUpos.le
        linarith
      linarith
    have hsqrtU : Real.sqrt (h:ℝ) ≤ (U:ℝ) := by
      have h1 : Real.sqrt (h:ℝ) ≤ Real.sqrt (U:ℝ) := Real.sqrt_le_sqrt hh_le_U
      have h2 : Real.sqrt (U:ℝ) ≤ (U:ℝ) := by
        rw [Real.sqrt_le_left hUpos.le]
        have hm := mul_le_mul_of_nonneg_left hU1 hUpos.le
        have hsq : (U:ℝ) * (U:ℝ) = (U:ℝ)^2 := by ring
        rw [← hsq]
        simpa using hm
      linarith
    have hVplus : (VCount t U : ℝ) + 1 ≤ C * (5 * (U:ℝ) + 2 * (2:ℝ)^h) / Real.sqrt (h:ℝ) + 1 := by
      have h' := add_le_add_right hV_bound 1
      simpa [add_comm, add_left_comm, add_assoc] using h'
    have hmain := caseA_arith C (VCount t U : ℝ) (U:ℝ) ((2:ℝ)^h) (Real.sqrt (h:ℝ))
      (Real.sqrt (Real.log X)) hCpos hUpos hsqrt_pos (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
      hVplus hsqrt_log hpow_le_U hsqrtU
    simpa [X] using hmain
  · push_neg at h4
    have hXle : (U:ℝ)/(t:ℝ) ≤ 4 := by
      rw [div_le_iff₀ htR]
      have hh : (U:ℝ) ≤ ((4 * t : ℕ) : ℝ) := Nat.cast_le.mpr (le_of_lt h4)
      have h : (U:ℝ) ≤ 4 * (t:ℝ) := by simpa [Nat.cast_mul] using hh
      exact h
    have hlog_le : Real.log ((U:ℝ)/t) ≤ 2 := by
      have hpos : (0:ℝ) < (U:ℝ)/t := by positivity
      have h1 : Real.log ((U:ℝ)/t) ≤ Real.log 4 := Real.log_le_log hpos hXle
      have h2 : Real.log (4:ℝ) = 2 * Real.log 2 := by
        rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
        norm_num
      linarith
    have hsq_le : Real.sqrt (Real.log ((U:ℝ)/t)) ≤ 2 := by
      have h1 : Real.sqrt (Real.log ((U:ℝ)/t)) ≤ Real.sqrt 2 := Real.sqrt_le_sqrt hlog_le
      have h2 : Real.sqrt 2 ≤ 2 := by
        rw [Real.sqrt_le_left (by norm_num : (0:ℝ) ≤ 2)]
        norm_num
      linarith
    have hV5 : (VCount t U : ℝ) ≤ 5 * (U:ℝ) := by
      have h1 : VCount t U ≤ 5 * U := by
        dsimp [VCount, Cnt]
        rw [Finset.filter_congr_decidable (s := Finset.range (5 * U))
          (p := fun i => FInd t (U + i + 1) ≠ FInd t (U + i))]
        exact (Finset.card_filter_le _ _).trans (by simp)
      exact_mod_cast h1
    have hmain := caseB_arith C (VCount t U : ℝ) (U:ℝ) (Real.sqrt (Real.log ((U:ℝ)/t)))
      hCpos hU1 hV5 (Real.sqrt_nonneg _) hsq_le
    exact hmain
