import Mathlib
import Conjectures.Bsd.FlatsIndstepDeployApiV1.M08ScaleCodeLoadTag

/-!
Segmented scans (`Seg`), bank scripts (`Script`/`Micro`), and block challenges (`Challenge`/`Keypad`/`Sheet`).
Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0),
`OAI/NumberTheory/HeckeWeil/Flats/Deploy/{Scan,Script,Blocks}.lean`.
-/

noncomputable section

namespace Conjectures.Bsd.FlatsIndstepDeployApiV1

open Conjectures.Bsd.ShaFlatsIndstepV1
open scoped Classical
open Finset

/-! ## Segmented scans, offsets, and scatter (`Deploy/Scan.lean`) -/

namespace Seg

variable {α β γ : Type} {n : ℕ} (z : γ) (step : β × γ → γ)

def states (x : Fin n → α × β) (a : α) : Fin (n + 1) → γ :=
  run n z (fun i c => if (x i).1 = a then step ((x i).2, c) else c)

def scan (x : Fin n → α × β) (i : Fin n) : γ :=
  states z step x (x i).1 i.castSucc

lemma states_zero (x : Fin n → α × β) (a : α) :
    states z step x a 0 = z := rfl

lemma states_step (x : Fin n → α × β) (a : α) (i : Fin n) :
    states z step x a i.succ =
      if (x i).1 = a then step ((x i).2, states z step x a i.castSucc)
      else states z step x a i.castSucc :=
  run_succ ..

lemma states_idle (x : Fin n → α × β) (a : α) (l r : Fin (n + 1)) (hle : l ≤ r)
    (h : ∀ i, l.val ≤ i.val → i.val < r.val → (x i).1 ≠ a) :
    states z step x a r = states z step x a l := by
  induction r using Fin.induction with
  | zero => rw [hle.antisymm (Fin.zero_le _)]
  | succ i ih =>
    rcases hle.eq_or_lt with rfl | _
    · rfl
    have : i.succ.val = i.val + 1 := rfl
    have : i.castSucc.val = i.val := rfl
    rw [states_step, ite_eq_right (h i (by omega) (by omega))]
    exact ih (by omega) (fun j u v => h j u (by omega))

def nextIdx (i : Fin n) : Fin n :=
  if h : i.val + 1 < n then ⟨_, h⟩ else i

def sorted (y : Fin n → α × β) : Fin n → γ :=
  let us := run n z (fun i c =>
    if (y i).1 = (y (nextIdx i)).1 then step ((y i).2, c) else z)
  fun i => us i.castSucc

lemma sorted_rule [Bus α] [Finite (Bus.Pin α)] (x : Fin n → α × β) :
    let σ := Tuple.sort (fun i => serial (x i).1)
    ∀ i, sorted z step (x ∘ σ) i = scan z step x (σ i) := by
  intro σ
  let y := x ∘ σ
  let key := fun i => (y i).1
  obtain ⟨mono, tie⟩ := Tuple.eq_sort_iff.mp
    (show σ = Tuple.sort (fun i => serial (x i).1) from rfl)
  change Monotone (serial ∘ key) at mono
  have t (j i : Fin n) (h : key j = key i) : j < i ↔ σ j < σ i := by
    rcases lt_trichotomy j i with l | rfl | r
    · exact iff_of_true l (lt_of_le_of_ne (tie l.le (congrArg serial h)) (σ.injective.ne l.ne))
    · simp
    · exact iff_of_false r.not_gt
        (lt_of_le_of_ne (tie r.le (congrArg serial h.symm)) (σ.injective.ne r.ne)).not_gt
  have first (i : Fin n) (h : ∀ j, j < i → key j ≠ key i) :
      scan z step x (σ i) = z := by
    unfold scan
    rw [states_idle _ _ _ _ 0 _ (Fin.zero_le _), states_zero]
    intro m
    obtain ⟨j, rfl⟩ := σ.surjective m
    intro _ jm e
    exact h j ((t j i e).mpr jm) e
  intro i
  change sorted z step y i = _
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    by_cases h : i.val = 0
    · rw [first i (by intro; omega)]
      simp only [sorted, show i.castSucc = 0 from Fin.ext h, run_zero]
    let j : Fin n := ⟨i.val - 1, by omega⟩
    have jvi : j.val + 1 = i.val := by simp [j]; omega
    have ji : j < i := by omega
    have ji' : i.castSucc = j.succ := Fin.ext jvi.symm
    have nx : nextIdx j = i :=
      (dite_eq_left (jvi.trans_lt i.isLt)).trans (Fin.ext jvi)
    simp only [sorted, ji', run_succ, nx]
    change (if key j = key i then step (_, sorted z step y j) else z) = _
    split
    · rename_i e
      rw [ih j ji]
      unfold scan; symm
      rw [states_idle _ _ _ _ (σ j).succ _ ((t _ _ e).mp ji),
        states_step, ite_eq_left (show (x (σ j)).1 = (x (σ i)).1 from e)]
      · rw [← show (x (σ j)).1 = (x (σ i)).1 from e]; rfl
      · intro a
        obtain ⟨l, rfl⟩ := σ.surjective a
        intro jl li ee
        have := (t _ _ (e.trans ee.symm)).mpr jl
        have := (t l i ee).mpr li
        omega
    · rename_i ne
      symm
      apply first
      intro l li e
      apply ne
      exact serial_injective <| (mono ji.le).antisymm <|
        (congrArg serial e.symm).trans_le (mono (by omega))

lemma sorted_gates [Bus α] [Bus β] [Bus γ] [Finite (Bus.Pin α)] [Finite (Bus.Pin β)]
    [Finite (Bus.Pin γ)] {k : ℕ} (hk : Gates step k) :
    Gates (sorted (α := α) (n := n) z step)
      (n * (2 * width α + k + 4 * width γ)) := by
  unfold sorted
  let S := Fin n → α × β
  let D0 := Deck.own S
  let rf : S → Fin (n + 1) → γ := fun y =>
    run n z (fun i c => if (y i).1 = (y (nextIdx i)).1 then step ((y i).2, c) else z)
  have hrun : Cost D0 rf (0 + ∑ _i : Fin n, (2 * width α + k + 4 * width γ)) := by
    refine CostAux.run_wire (fun _ => z)
      (fun y i c => if (y i).1 = (y (nextIdx i)).1 then step ((y i).2, c) else z)
      (CostAux.const D0 z) (fun i => ?_)
    let prev : S → γ := fun y => rf y i.castSucc
    let D1 := deckAdd D0 prev
    have hy : Cost D1 (fun y : S => y) 0 := CostAux.weaken (CostAux.own S) prev
    have heq : Cost D1 (fun y : S => (y i).1 = (y (nextIdx i)).1) (2 * width α) := by
      have h1 := CostAux.map
        (CostAux.pair (CostAux.fst (CostAux.eval hy i)) (CostAux.fst (CostAux.eval hy (nextIdx i))))
        GatesAux.eq_pin
      exact CostAux.le h1 (by omega)
    have hstep : Cost D1 (fun y : S => step ((y i).2, prev y)) k := by
      have h1 := CostAux.map (CostAux.pair (CostAux.snd (CostAux.eval hy i)) (CostAux.last D0 prev)) hk
      exact CostAux.le h1 (by omega)
    have hite := CostAux.itePin heq hstep (CostAux.const D1 z)
    exact CostAux.le hite (by omega)
  have hout_inner : Cost (deckAdd D0 rf) (fun (y : S) (i : Fin n) => rf y i.castSucc) 0 := by
    have hpi : Cost (deckAdd D0 rf) (fun (y : S) (i : Fin n) => rf y i.castSucc) (∑ _i : Fin n, 0) :=
      CostAux.pi fun i => CostAux.eval (CostAux.last D0 rf) i.castSucc
    exact CostAux.le hpi (by simp)
  have hout := CostAux.bind hrun hout_inner
  refine CostAux.le hout ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, zero_add, add_zero]
  exact le_rfl

lemma scan_gates [Bus α] [Bus β] [Bus γ] [Finite (Bus.Pin α)] [Finite (Bus.Pin β)]
    [Finite (Bus.Pin γ)] {k : ℕ} (hk : Gates step k) :
    Gates (scan (α := α) (n := n) z step)
      (2 ^ (shield 50) * sortCost n (width α + width β + width γ + k)) := by
  let S := Fin n → α × β
  let D0 := Deck.own S
  let keysF : S → Fin n → Fin (2 ^ width α) := fun x i => serial (x i).1
  have hkeys : Cost D0 keysF 0 := by
    have hpi : Cost D0 keysF (∑ _i : Fin n, 0) :=
      CostAux.pi fun i => CostAux.map (CostAux.fst (CostAux.eval (CostAux.own S) i)) GatesAux.serial_wire
    exact CostAux.le hpi (by simp)
  let yF : S → Fin n → α × β := fun x => reorder (keysF x) x
  have hy : Cost D0 yF
      (sortCost n (128 * (1 + Nat.clog 2 (2 ^ width α)) + width (Fin (2 ^ width α)) + width (α × β))) := by
    have h1 := CostAux.map (CostAux.pair hkeys (CostAux.own S))
      (GatesAux.reorder_wire (α := Fin (2 ^ width α)) (β := α × β) GatesAux.fin_le)
    exact CostAux.le h1 (by omega)
  have hsorted := CostAux.map hy (sorted_gates (α := α) (β := β) (γ := γ) z step hk)
  have hsidx := CostAux.map hkeys
    (GatesAux.sortIdx_wire (n := n) (α := Fin (2 ^ width α)) GatesAux.fin_le)
  have hout := CostAux.map (CostAux.pair hsidx hsorted)
    (GatesAux.reorder_wire (α := Fin n) (β := γ) GatesAux.fin_le)
  have hbound :
      (0 + sortCost n (128 * (1 + Nat.clog 2 (2 ^ width α)) + width (Fin (2 ^ width α)) + width (Fin n))) +
      (sortCost n (128 * (1 + Nat.clog 2 (2 ^ width α)) + width (Fin (2 ^ width α)) + width (α × β)) +
        n * (2 * width α + k + 4 * width γ)) +
      sortCost n (128 * (1 + Nat.clog 2 n) + width (Fin n) + width γ) ≤
      2 ^ (shield 50) * sortCost n (width α + width β + width γ + k) := by
    unfold sortCost
    rw [shield_eq, shield_eq, width_fin, width_fin, width_prod,
      Nat.clog_pow 2 (width α) (by decide)]
    set h := Nat.clog 2 n
    set B := 2 ^ 64 * (1 + n) * (1 + h) ^ 2
    set C := 1 + h + (width α + width β + width γ + k)
    have h1 : 1 + h + (128 * (1 + width α) + width α + h) ≤ 256 * C := by omega
    have h2 : 1 + h + (128 * (1 + width α) + width α + (width α + width β)) ≤ 256 * C := by omega
    have h3 : 1 + h + (128 * (1 + h) + h + width γ) ≤ 256 * C := by omega
    have h4 : n * (2 * width α + k + 4 * width γ) ≤ 4 * (B * C) := by
      have hB : n ≤ B := by
        have : 1 ≤ (1 + h) ^ 2 := by nlinarith
        calc n ≤ 2 ^ 64 * (1 + n) := by omega
          _ = 2 ^ 64 * (1 + n) * 1 := (mul_one _).symm
          _ ≤ B := Nat.mul_le_mul_left _ this
      have hC : 2 * width α + k + 4 * width γ ≤ 4 * C := by omega
      calc n * (2 * width α + k + 4 * width γ) ≤ B * (4 * C) := Nat.mul_le_mul hB hC
        _ = 4 * (B * C) := by ring
    have ha : B * (1 + h + (128 * (1 + width α) + width α + h)) ≤ B * (256 * C) :=
      Nat.mul_le_mul_left B h1
    have hb : B * (1 + h + (128 * (1 + width α) + width α + (width α + width β))) ≤ B * (256 * C) :=
      Nat.mul_le_mul_left B h2
    have hc : B * (1 + h + (128 * (1 + h) + h + width γ)) ≤ B * (256 * C) :=
      Nat.mul_le_mul_left B h3
    have h772 : 772 * (B * C) ≤ 2 ^ 50 * (B * C) := by gcongr; norm_num
    linarith
  refine CostAux.congr (CostAux.le hout hbound) ?_
  intro x
  funext i
  simp [yF, keysF, reorder, sortIdx, Tuple.sort_perm, sorted_rule]

/-! ### Offsets -/

variable {ι : Type} [Fintype ι] {d : ℕ} (w : ι → α × Fin d)

def charge (k : ℕ) (a : α) :=
  ∑ j, if ((Finite.equivFin ι) j).val < k ∧ (w j).1 = a then (w j).2.val else 0

lemma charge_lt (k) (a : α) : charge w k a < Nat.card ι * d + 1 := by
  apply Nat.lt_succ_of_le
  exact le_trans (sum_le_card_nsmul _ _ d (fun j _ => by split; exact (w j).2.isLt.le; simp))
    (by simp [Nat.card_eq_fintype_card])

def offset (i : ι) : Fin (Nat.card ι * d + 1) :=
  ⟨charge w ((Finite.equivFin ι) i).val (w i).1, charge_lt ..⟩

lemma charge_step (i : ι) (a : α) :
    charge w (((Finite.equivFin ι) i).val + 1) a =
    charge w ((Finite.equivFin ι) i).val a + if (w i).1 = a then (w i).2.val else 0 := by
  unfold charge
  rw [← Fintype.sum_ite_eq' i (fun i => if (w i).1 = a then (w i).2.val else 0), ← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  by_cases h : j = i
  · subst j; simp
  · have ne : ((Finite.equivFin ι) j).val ≠ ((Finite.equivFin ι) i).val :=
      fun e => h ((Finite.equivFin ι).injective (Fin.ext e))
    simp only [ite_eq_right h, add_zero,
      show ((Finite.equivFin ι) j).val < ((Finite.equivFin ι) i).val + 1 ↔
        ((Finite.equivFin ι) j).val < ((Finite.equivFin ι) i).val by omega]

lemma offset_end (i : ι) :
    (offset w i).val + (w i).2.val ≤ ∑ j, if (w j).1 = (w i).1 then (w j).2.val else 0 := by
  have h := charge_step w i (w i).1
  rw [ite_eq_left rfl] at h
  simp only [offset, ← h]
  exact sum_le_sum fun j _ => by split; rename_i hj; rw [ite_eq_left hj.2]; simp

lemma offset_le {i j : ι} (e : (w i).1 = (w j).1)
    (lt : (Finite.equivFin ι) i < (Finite.equivFin ι) j) :
    (offset w i).val + (w i).2.val ≤ (offset w j).val := by
  have h := charge_step w i (w i).1
  rw [ite_eq_left rfl] at h
  simp only [offset, ← h]
  exact sum_le_sum fun k _ => by
    split
    · rename_i hk
      rw [ite_eq_left ⟨by omega, hk.2.trans e⟩]
    · simp

lemma offset_inj {i j : ι} (e : (w i).1 = (w j).1) {k l : ℕ}
    (hi : k < (w i).2.val) (hj : l < (w j).2.val)
    (h : (offset w i).val + k = (offset w j).val + l) : i = j ∧ k = l := by
  rcases lt_trichotomy ((Finite.equivFin ι) i) ((Finite.equivFin ι) j) with a | a | a
  · have := offset_le w e a; omega
  · simp at a; subst j; exact ⟨rfl, by omega⟩
  · have := offset_le w e.symm a; omega

lemma offset_gates [Bus α] [Finite (Bus.Pin α)] :
    Gates (offset (ι := ι) (α := α) (d := d))
      (2 ^ (shield 120) * sortCost (Nat.card ι) (width α + Nat.clog 2 d)) := by
  let M := Nat.card ι * d + 1
  let inc : Fin d × Fin M → Fin M := fun p =>
    let k := p.2.val + p.1.val
    if h : k < M then ⟨k, h⟩ else 0
  have hi : Gates inc (2 ^ 24 * (1 + Nat.clog 2 d + Nat.clog 2 M)) := by
    apply GatesAux.via_fin
    let S := Fin d × Fin M
    let D0 := Deck.own S
    have hp1 : Cost D0 (fun p : S => p.1.val) 0 := CostAux.fin_val (CostAux.fst (CostAux.own S))
    have hp2 : Cost D0 (fun p : S => p.2.val) 0 := CostAux.fin_val (CostAux.snd (CostAux.own S))
    have hsum := CostAux.addNat hp2 hp1
    have hlt := CostAux.ltNat hsum (CostAux.const D0 M)
    have hite := CostAux.iteNat hlt hsum (CostAux.const D0 0)
    have hsp1 : span (fun p : S => p.1.val) ≤ Nat.clog 2 d :=
      span_le_of_lt (fun p => p.1.isLt.trans_le (Nat.le_pow_clog (by decide : 1 < 2) d))
    have hsp2 : span (fun p : S => p.2.val) ≤ Nat.clog 2 M :=
      span_le_of_lt (fun p => p.2.isLt.trans_le (Nat.le_pow_clog (by decide : 1 < 2) M))
    have hspM : span (fun _ : S => M) ≤ 1 + Nat.clog 2 M :=
      span_le_of_lt (fun _ => by
        have h1 := Nat.le_pow_clog (by decide : 1 < 2) M
        rw [pow_add, pow_one]; have := pow_pos (by decide : 0 < 2) (Nat.clog 2 M); omega)
    have hsps : span (fun p : S => p.2.val + p.1.val) ≤ 1 + max (Nat.clog 2 d) (Nat.clog 2 M) :=
      span_le_of_lt (fun p => by
        have h1 : p.1.val < 2 ^ max (Nat.clog 2 d) (Nat.clog 2 M) :=
          p.1.isLt.trans_le ((Nat.le_pow_clog (by decide : 1 < 2) d).trans
            (Nat.pow_le_pow_right (by decide : 0 < 2) (le_max_left (Nat.clog 2 d) (Nat.clog 2 M))))
        have h2 : p.2.val < 2 ^ max (Nat.clog 2 d) (Nat.clog 2 M) :=
          p.2.isLt.trans_le ((Nat.le_pow_clog (by decide : 1 < 2) M).trans
            (Nat.pow_le_pow_right (by decide : 0 < 2) (le_max_right (Nat.clog 2 d) (Nat.clog 2 M))))
        rw [pow_add, pow_one]; omega)
    have hsp0 : span (fun _ : S => (0 : ℕ)) ≤ 1 := span_le_of_lt (b := 1) (fun _ => by decide)
    exact CostAux.congr (CostAux.le hite (by omega)) (fun p => by dsimp only [inc]; split <;> rfl)
  let e := Finite.equivFin ι
  let S := ι → α × Fin d
  let D0 := Deck.own S
  have hperm : Cost D0 (fun (w : S) (j : Fin (Nat.card ι)) => w (e.symm j)) 0 := by
    have hpi : Cost D0 (fun (w : S) (j : Fin (Nat.card ι)) => w (e.symm j))
        (∑ _j : Fin (Nat.card ι), 0) :=
      CostAux.pi fun j => CostAux.eval (CostAux.own S) (e.symm j)
    exact CostAux.le hpi (by simp)
  let yF : S → Fin (Nat.card ι) → Fin M := fun w => scan 0 inc (fun j => w (e.symm j))
  have hy := CostAux.map hperm (scan_gates (α := α) (β := Fin d) (γ := Fin M) 0 inc hi)
  have hout_inner : Cost (deckAdd D0 yF) (fun (w : S) (i : ι) => yF w (e i)) 0 := by
    have hpi : Cost (deckAdd D0 yF) (fun (w : S) (i : ι) => yF w (e i)) (∑ _i : ι, 0) :=
      CostAux.pi fun i => CostAux.eval (CostAux.last D0 yF) (e i)
    exact CostAux.le hpi (by simp)
  have hout := CostAux.bind hy hout_inner
  have hclogM : Nat.clog 2 M ≤ 2 + Nat.clog 2 (Nat.card ι) + Nat.clog 2 d := by
    apply ScaleAux.clog_le_of_le_pow
    have h1 := Nat.le_pow_clog (by decide : 1 < 2) (Nat.card ι)
    have h2 := Nat.le_pow_clog (by decide : 1 < 2) d
    have h3 : Nat.card ι * d ≤ 2 ^ (Nat.clog 2 (Nat.card ι) + Nat.clog 2 d) := by
      rw [pow_add]; exact Nat.mul_le_mul h1 h2
    have h4 : 0 < 2 ^ (Nat.clog 2 (Nat.card ι) + Nat.clog 2 d) := pow_pos (by decide) _
    change Nat.card ι * d + 1 ≤ 2 ^ (2 + Nat.clog 2 (Nat.card ι) + Nat.clog 2 d)
    rw [show 2 + Nat.clog 2 (Nat.card ι) + Nat.clog 2 d =
        2 + (Nat.clog 2 (Nat.card ι) + Nat.clog 2 d) by omega, pow_add]
    omega
  have hbound :
      (0 + 2 ^ (shield 50) *
        sortCost (Nat.card ι)
          (width α + width (Fin d) + width (Fin M) + 2 ^ 24 * (1 + Nat.clog 2 d + Nat.clog 2 M))) + 0 ≤
      2 ^ (shield 120) * sortCost (Nat.card ι) (width α + Nat.clog 2 d) := by
    unfold sortCost
    rw [shield_eq, shield_eq, shield_eq, width_fin, width_fin, zero_add, add_zero]
    set h := Nat.clog 2 (Nat.card ι)
    set B := 2 ^ 64 * (1 + Nat.card ι) * (1 + h) ^ 2
    set C := 1 + h + (width α + Nat.clog 2 d)
    have hC : 1 + h + (width α + Nat.clog 2 d + Nat.clog 2 M +
        2 ^ 24 * (1 + Nat.clog 2 d + Nat.clog 2 M)) ≤ 2 ^ 28 * C := by omega
    calc 2 ^ 50 * (B * (1 + h + (width α + Nat.clog 2 d + Nat.clog 2 M +
          2 ^ 24 * (1 + Nat.clog 2 d + Nat.clog 2 M))))
        ≤ 2 ^ 50 * (B * (2 ^ 28 * C)) := by gcongr
      _ = (2 ^ 50 * 2 ^ 28) * (B * C) := by ring
      _ ≤ 2 ^ 120 * (B * C) := by gcongr; norm_num
  refine CostAux.congr (CostAux.le hout hbound) ?_
  intro w
  have st (a) (k) : (states 0 inc (fun j => w (e.symm j)) a k).val =
      charge w k.val a := by
    induction k using Fin.induction with
    | zero => simp [states_zero, charge]
    | succ j ih =>
      have he := charge_step w (e.symm j) a
      rw [show (Finite.equivFin ι) (e.symm j) = j from e.apply_symm_apply _] at he
      rw [states_step, Fin.val_succ]
      simp only [Fin.val_castSucc] at ih
      split
      · rename_i ok
        rw [ite_eq_left ok] at he
        generalize states 0 inc _ a j.castSucc = q at ih ⊢
        simp only [inc, ih, ← he, M, charge_lt, dite_true]
      · rename_i no
        rw [ih, he, ite_eq_right no, Nat.add_zero]
  ext i
  simp [yF, scan, offset, st]; rfl

/-! ### Scatter -/

variable [Finite α]

def overwrite (q : Option β × Option β) : Option β :=
  if q.1.isSome then q.1 else q.2

lemma overwrite_gates [Bus β] [Finite (Bus.Pin β)] :
    Gates (overwrite (β := β)) (4 * (width β + 1)) := by
  unfold overwrite
  let S := Option β × Option β
  let D0 := Deck.own S
  have h1 : Cost D0 (fun q : S => q.1) 0 := CostAux.fst (CostAux.own S)
  have h2 : Cost D0 (fun q : S => q.2) 0 := CostAux.snd (CostAux.own S)
  have hc : Cost D0 (fun q : S => q.1.isSome = true) 0 :=
    CostAux.map (CostAux.map h1 GatesAux.isSome) GatesAux.true_eq
  have hite := CostAux.itePin hc h1 h2
  rw [width_option] at hite
  exact CostAux.le hite (by omega)

def line (x : ι → α × Option β) :=
  Fin.append (fun j => x ((Finite.equivFin ι).symm j))
    (fun j => ((Finite.equivFin α).symm j, none))

def scatter (x : ι → α × Option β) : α → Option β :=
  let y := scan none overwrite (line x)
  fun a => y (((Finite.equivFin α) a).natAdd _)

lemma scatter_gates [Bus α] [Bus β] [Finite (Bus.Pin α)] [Finite (Bus.Pin β)] :
    Gates (scatter (ι := ι) (α := α) (β := β))
      (2 ^ (shield 100) * sortCost (Nat.card ι + Nat.card α) (width α + width β)) := by
  unfold scatter line
  let S := ι → α × Option β
  let D0 := Deck.own S
  let m := Nat.card ι
  let r := Nat.card α
  have h1 : Cost D0 (fun (x : S) (j : Fin m) => x ((Finite.equivFin ι).symm j)) 0 := by
    have hpi : Cost D0 (fun (x : S) (j : Fin m) => x ((Finite.equivFin ι).symm j)) (∑ _j : Fin m, 0) :=
      CostAux.pi fun j => CostAux.eval (CostAux.own S) _
    exact CostAux.le hpi (by simp)
  have h2 : Cost D0 (fun (_ : S) (j : Fin r) => ((Finite.equivFin α).symm j, (none : Option β))) 0 :=
    CostAux.const D0 _
  have hline : Cost D0 (fun x : S =>
      Fin.append (fun j : Fin m => x ((Finite.equivFin ι).symm j))
        (fun j : Fin r => ((Finite.equivFin α).symm j, (none : Option β)))) 0 :=
    CostAux.map (CostAux.pair h1 h2) GatesAux.append_fin
  let yF : S → Fin (m + r) → Option β := fun x =>
    scan none overwrite (Fin.append (fun j : Fin m => x ((Finite.equivFin ι).symm j))
      (fun j : Fin r => ((Finite.equivFin α).symm j, (none : Option β))))
  have hy := CostAux.map hline
    (scan_gates (α := α) (β := Option β) (γ := Option β) (n := m + r) none overwrite overwrite_gates)
  have hout_inner : Cost (deckAdd D0 yF) (fun (x : S) (a : α) => yF x (((Finite.equivFin α) a).natAdd m)) 0 := by
    have hpi : Cost (deckAdd D0 yF) (fun (x : S) (a : α) => yF x (((Finite.equivFin α) a).natAdd m))
        (tally (fun _ : α => 0)) :=
      CostAux.pi' (D := deckAdd D0 yF)
        (fun (x : S) (a : α) => yF x (((Finite.equivFin α) a).natAdd m)) (fun _ => 0)
        (fun a => CostAux.eval (CostAux.last D0 yF) (((Finite.equivFin α) a).natAdd m))
    rwa [tally_zero] at hpi
  have hout := CostAux.bind hy hout_inner
  refine CostAux.le hout ?_
  unfold sortCost
  rw [shield_eq, shield_eq, shield_eq, width_option, zero_add, add_zero]
  set h := Nat.clog 2 (m + r)
  set B := 2 ^ 64 * (1 + (m + r)) * (1 + h) ^ 2
  set C := 1 + h + (width α + width β)
  have hC : 1 + h + (width α + (width β + 1) + (width β + 1) + 4 * (width β + 1)) ≤ 16 * C := by
    omega
  calc 2 ^ 50 * (B * (1 + h + (width α + (width β + 1) + (width β + 1) + 4 * (width β + 1))))
      ≤ 2 ^ 50 * (B * (16 * C)) := by gcongr
    _ = (2 ^ 50 * 16) * (B * C) := by ring
    _ ≤ 2 ^ 100 * (B * C) := by gcongr; norm_num

lemma scatter_spec (x : ι → α × Option β) (a : α) :
    (scatter x a = none ∧ ∀ i, (x i).1 = a → (x i).2 = none) ∨
    ∃ i b, x i = (a, some b) ∧ scatter x a = some b := by
  unfold scatter scan
  simp only [line, Fin.append_right, Equiv.symm_apply_apply]
  have h k :
      (states none overwrite (line x) a k = none ∧
        ∀ j, j.val < k.val → (line x j).1 = a → (line x j).2 = none) ∨
      ∃ j b, line x j = (a, some b) ∧ states none overwrite (line x) a k = some b := by
    induction k using Fin.induction with
    | zero => simp [states_zero]
    | succ j ih =>
      rw [states_step]
      by_cases ok : (line x j).1 = a ∧ (line x j).2.isSome
      · obtain ⟨e, b, z⟩ := And.imp_right Option.isSome_iff_exists.mp ok
        exact .inr ⟨j, b, Prod.ext e z, by simp [e, z, overwrite]⟩
      push Not at ok
      rw [show (if (line x j).1 = a then overwrite ((line x j).2, _) else _) = _ from
        (ite_eq_right_iff.mpr (fun e => by simp [overwrite, ok e]))]
      rcases ih with ⟨z, t⟩ | v
      · left; refine ⟨z, fun i l e => ?_⟩
        rcases (show i ≤ j from Nat.lt_succ_iff.mp l).lt_or_eq with lt | rfl
        · exact t i lt e
        · simpa using ok e
      · exact .inr v
  rcases h (((Finite.equivFin α) a).natAdd (Nat.card ι)).castSucc with ⟨z, t⟩ | ⟨j, b, p, q⟩
  · left; refine ⟨z, fun i => ?_⟩
    specialize t (((Finite.equivFin ι) i).castAdd _) (by
      change ((Finite.equivFin ι) i).val < Nat.card ι + _; omega)
    simpa [line] using t
  · induction j using Fin.addCases with
    | left j => exact .inr ⟨_, _, by simpa [line] using p, q⟩
    | right j => simp [line] at p

lemma scatter_has (x : ι → α × Option β) {a : α} {b : β} (h : scatter x a = some b) :
    ∃ i, x i = (a, some b) := by
  have t := scatter_spec x a
  rw [h] at t
  obtain ⟨i, c, k, l⟩ := t.resolve_left (by simp)
  exact ⟨i, Option.some.inj l ▸ k⟩

lemma scatter_eq (x : ι → α × Option β) {a : α} {b : β} {i : ι}
    (h : x i = (a, some b)) (inj : ∀ j u, x j = (a, some u) → j = i) :
    scatter x a = some b := by
  rcases scatter_spec x a with ⟨_, t⟩ | ⟨j, u, k, l⟩
  · specialize t i; simp [h] at t
  · rw [inj j u k, h] at k
    exact l.trans (congrArg Prod.snd k.symm)

end Seg

/-! ## Bank scripts and micro-programs (`Deploy/Script.lean`) -/

namespace ScaleDeploy

variable (c : Scale)

def bankLen := 2 * c.maxInputs
def bankCount := c.pageCount * c.T / c.maxInputs + 1
abbrev Bank := Fin (bankCount c)
abbrev Position := Fin (bankLen c)
abbrev ReadAt := Position c × Fin c.q
abbrev Shelf := ReadAt c → Bool
abbrev Saved := c.TaskState × SignType
abbrev Script := Position c → Option (c.Size × c.TaskKey)

lemma bankLen_pos (c : Scale) : 0 < bankLen c := by
  unfold bankLen; have := ScaleAux.maxInputs_pos c; omega

lemma bankCount_pos (c : Scale) : 0 < bankCount c := Nat.succ_pos _

variable {c}

namespace Script

def itemSize (i : Option (c.Size × c.TaskKey)) : ℕ :=
  i.elim 0 (fun p => p.1.val + 1)

def fits (s : Script c) : Prop :=
  (∑ j, itemSize (s j)) ≤ bankLen c

def move (j : Position c) (i : c.Size) : Position c :=
  if h : j.val + i.val < bankLen c then ⟨_, h⟩ else j

def input (j : Position c) (a : c.Size) (x : Shelf c) : c.Size → Bits c.q :=
  fun i k => if i ≤ a then x (move j i, k) else false

def itemSign (d : c.Dictionary) (x : Shelf c) (j : Position c)
    (i : Option (c.Size × c.TaskKey)) : SignType :=
  i.elim 1 (fun p => (d p.1 p.2).eval (p.1.val + 1) (input j p.1 x))

def value (s : Script c) (d : c.Dictionary) (x : Shelf c) :=
  ∏ j, itemSign d x j (s j)

end Script

namespace Micro

def someRead : ReadAt c := (⟨0, bankLen_pos c⟩, ⟨0, ScaleAux.q_pos c⟩)

structure BitOp (c : Scale) where
  ask : Saved c → ReadAt c
  act : Shelf c → Saved c → Saved c
  congr (x y u) : x (ask u) = y (ask u) → act x u = act y u

def pureOp (f : Saved c → Saved c) : BitOp c :=
  ⟨fun _ => someRead, fun _ => f, by intros; rfl⟩

abbrev Program (c : Scale) := ℕ → BitOp c

def state (p : Program c) (x : Shelf c) (u : Saved c) : ℕ → Saved c
  | 0 => u
  | t + 1 => (p t).act x (state p x u t)

variable {m n : ℕ}

def Can (n : ℕ) (f : Shelf c → Saved c → Saved c) : Prop :=
  ∃ p : Program c, ∀ x u, state p x u n = f x u

lemma Can.rep (n : ℕ) (f : BitOp c) : Can n (fun x => (f.act x)^[n]) := by
  refine ⟨fun _ => f, fun x u => ?_⟩
  dsimp only
  induction n with
  | zero => rfl
  | succ n ih => rw [state, ih, Function.iterate_succ_apply']

lemma Can.pure (f : Saved c → Saved c) : Can 1 (fun _ => f) :=
  Can.rep 1 (pureOp f)

lemma Can.idle (n : ℕ) : Can (c := c) n (fun _ => id) := by
  have h := Can.rep n (pureOp (c := c) id)
  simpa [pureOp] using h

lemma Can.chain {f g : Shelf c → Saved c → Saved c}
    (hf : Can m f) (hg : Can n g) : Can (m + n) (fun x u => g x (f x u)) := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  let r := fun t => if t < m then p t else q (t - m)
  refine ⟨r, fun x u => ?_⟩
  dsimp only
  rw [← hq]
  suffices ∀ k, state r x u (m + k) = state q x (f x u) k from this _
  intro k; induction k with
  | zero =>
    rw [state, ← hp, Nat.add_zero]
    suffices ∀ k ≤ m, state r x u k = state p x u k from this _ le_rfl
    intro k; induction k with
    | zero => intro; rfl
    | succ k ih =>
      intro h; rw [state, state, ih (by omega)]
      have : r k = p k := ite_eq_left h
      rw [this]
  | succ k ih =>
    rw [← Nat.add_assoc, state, state, ih]
    have : r (m + k) = q k := by simp [r]
    rw [this]

def Earn (n : ℕ) (v : Shelf c → SignType) : Prop :=
  ∃ f, Can n f ∧ ∀ x u, (f x u).2 = u.2 * v x

lemma Earn.one (n : ℕ) : Earn (c := c) n (fun _ => 1) :=
  ⟨_, Can.idle n, by simp⟩

lemma Earn.mul {v w : Shelf c → SignType} (h : Earn m v) (j : Earn n w) :
    Earn (m + n) (fun x => v x * w x) := by
  obtain ⟨_, f, h⟩ := h; obtain ⟨_, g, j⟩ := j
  exact ⟨_, f.chain g, fun x u => by simp [j, h, mul_assoc]⟩

lemma Earn.prod {ι : Type} (s : Finset ι) {v : ι → Shelf c → SignType} {b : ι → ℕ}
    (h : ∀ i, Earn (b i) (v i)) :
    Earn (∑ i ∈ s, b i) (fun x => ∏ i ∈ s, v i x) := by
  induction s using Finset.induction_on with
  | empty => simpa using Earn.one (c := c) 0
  | @insert i s hi ih => simpa [hi] using (h i).mul ih

lemma Earn.weaken {v : Shelf c → SignType} (h : Earn m v) (e : m ≤ n) : Earn n v := by
  simpa [Nat.add_sub_of_le e] using h.mul (Earn.one (n - m))

open Script

def jobStep (p : c.Processor) (j : Position c) (a : c.Size) : BitOp c where
  ask u := (p.query u.1).elim someRead (fun b => (move j b.1, b.2))
  act x u := (p.run (input j a x) u.1, u.2)
  congr x y u := by
    unfold Scale.Processor.run
    cases p.query u.1 <;> simp only [Option.elim_none, Option.elim_some, input]
    · intro; trivial
    · intro e; rw [e]

lemma item (d : c.Dictionary) (j : Position c) (i : Option (c.Size × c.TaskKey)) :
    Earn (10 * itemSize i * c.q) (fun x => itemSign d x j i) := by
  rcases i with _ | ⟨a, k⟩
  · exact Earn.one _
  let p := d a k
  let n := 8 * (a.val + 1) * c.q
  let op := jobStep p j a
  refine Earn.weaken ⟨_, ((Can.pure (fun u => (p.start, u.2))).chain (Can.rep n op)).chain
    (Can.pure (fun u => (u.1, u.2 * p.finish u.1))), fun x u => ?_⟩ ?_
  · dsimp only
    have h (m) : (op.act x)^[m] (p.start, u.2) =
        ((p.run (input j a x))^[m] p.start, u.2) := by
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
        rfl
    rw [h]
    rfl
  · change 1 + (8 * (a.val + 1) * c.q) + 1 ≤ 10 * (a.val + 1) * c.q
    have hq : 1 ≤ c.q := ScaleAux.q_pos c
    have h1 : 1 ≤ (a.val + 1) * c.q := Nat.mul_pos (Nat.succ_pos _) hq
    rw [mul_assoc, mul_assoc]
    omega

lemma script {s : Script c} (h : Script.fits s) (d : c.Dictionary) :
    Earn (10 * bankLen c * c.q) (Script.value s d) :=
  Earn.weaken (Earn.prod univ (fun j => item d j (s j))) <| by
    rw [← sum_mul, ← mul_sum]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h)

def clean : Saved c := (fun _ => false, 1)

lemma findProgram (d : c.Dictionary) (hn : 10 * bankLen c * c.q ≤ n) :
    ∃ b : Script c → Program c, ∀ s, Script.fits s → ∀ x, (state (b s) x clean n).2 = Script.value s d x := by
  suffices ∀ s : Script c, ∃ p : Program c,
      Script.fits s → ∀ x, (state p x clean n).2 = Script.value s d x from Classical.skolem.mp this
  intro s
  by_cases h : Script.fits s
  · obtain ⟨f, ⟨p, e⟩, h⟩ := (script h d).weaken hn
    refine ⟨p, fun _ x => ?_⟩
    rw [e, h]; exact one_mul _
  · exact ⟨fun _ => pureOp id, fun e => (h e).elim⟩

end Micro

/-! ## Block challenges (`Deploy/Blocks.lean`) -/

section Blocks

variable (c : Scale)

def microLen := c.h / c.s
def microCount := 64 * bankLen c * c.q / microLen c

abbrev BlockId := Fin (microCount c)
abbrev MicroId := Fin (microLen c)

lemma microLen_pow2 (c : Scale) : microLen c = 2 ^ (10000 * c.dp - c.S) := by
  unfold microLen
  have hle : c.S ≤ 10000 * c.dp := by have := ScaleAux.dp_ge c; omega
  rw [ScaleAux.h_pow2 c, c.s_eq]
  exact Nat.pow_div hle (by decide)

lemma microLen_pos (c : Scale) : 0 < microLen c := ScaleAux.h_div_s_pos c

lemma microLen_dvd_q (c : Scale) : microLen c ∣ c.q := by
  rw [microLen_pow2 c, ScaleAux.q_pow2 c]
  apply pow_dvd_pow 2
  have := c.dH_eq; have := ScaleAux.dJ_ge c; have := ScaleAux.dp_ge c; omega

lemma microCount_mul (c : Scale) : microCount c * microLen c = 64 * bankLen c * c.q := by
  unfold microCount
  apply Nat.div_mul_cancel
  exact dvd_mul_of_dvd_right (microLen_dvd_q c) _

lemma microCount_pos (c : Scale) : 0 < microCount c := by
  have h := microCount_mul c
  have hpos : 0 < 64 * bankLen c * c.q := by
    have := bankLen_pos c; have := ScaleAux.q_pos c; positivity
  by_contra! h0
  rw [Nat.le_zero.mp h0, zero_mul] at h
  omega

lemma blockBudget (c : Scale) : 10 * bankLen c * c.q ≤ microCount c * microLen c := by
  rw [microCount_mul c]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))

instance (c : Scale) : NeZero (bankLen c) := ⟨(bankLen_pos c).ne'⟩
instance (c : Scale) : NeZero (bankCount c) := ⟨(bankCount_pos c).ne'⟩
instance (c : Scale) : NeZero (microCount c) := ⟨(microCount_pos c).ne'⟩
instance (c : Scale) : NeZero (microLen c) := ⟨(microLen_pos c).ne'⟩

structure Challenge where
  script : Script c
  block : BlockId c
  before : Saved c
  afterState : Saved c
  questions : MicroId c → ReadAt c
  answers : MicroId c → Bool

def challengeEquiv (c : Scale) :
    Challenge c ≃ Script c × BlockId c × Saved c × Saved c ×
      (MicroId c → ReadAt c) × (MicroId c → Bool) where
  toFun x := (x.script, x.block, x.before, x.afterState, x.questions, x.answers)
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2⟩
  left_inv x := by cases x; rfl
  right_inv p := by cases p; rfl

instance (c : Scale) : Bus (Challenge c) := Bus.equiv (challengeEquiv c)
instance (c : Scale) : Finite (Bus.Pin (Challenge c)) :=
  inferInstanceAs (Finite (Bus.Pin (Script c × BlockId c × Saved c × Saved c ×
    (MicroId c → ReadAt c) × (MicroId c → Bool))))
instance readySignType : Ready SignType := ReadyAux.equiv signEquiv
instance readySaved (c : Scale) : Ready (Saved c) := readyProd
instance readyReadAt (c : Scale) : Ready (ReadAt c) := readyProd
instance readyScript (c : Scale) : Ready (Script c) := by
  let _ : Ready (c.Size × c.TaskKey) := readyProd
  let _ : Ready (Option (c.Size × c.TaskKey)) := readyOption
  exact readyPi
instance (c : Scale) : Ready (Challenge c) := by
  let _ : Ready (MicroId c → ReadAt c) := readyPi
  let _ : Ready (MicroId c → Bool) := readyPi
  let _ : Ready ((MicroId c → ReadAt c) × (MicroId c → Bool)) := readyProd
  let _ : Ready (Saved c × (MicroId c → ReadAt c) × (MicroId c → Bool)) := readyProd
  let _ : Ready (Saved c × Saved c × (MicroId c → ReadAt c) × (MicroId c → Bool)) := readyProd
  let _ : Ready (BlockId c × Saved c × Saved c × (MicroId c → ReadAt c) × (MicroId c → Bool)) := readyProd
  let _ : Ready (Script c × BlockId c × Saved c × Saved c × (MicroId c → ReadAt c) × (MicroId c → Bool)) := readyProd
  exact ReadyAux.equiv (challengeEquiv c)

abbrev Keypad := Challenge c → Bool

structure Sheet where
  states : Fin (microCount c + 1) → Saved c
  queries : BlockId c × MicroId c → ReadAt c

def sheetEquiv (c : Scale) :
    Sheet c ≃ (Fin (microCount c + 1) → Saved c) × (BlockId c × MicroId c → ReadAt c) where
  toFun x := (x.states, x.queries)
  invFun p := ⟨p.1, p.2⟩
  left_inv x := by cases x; rfl
  right_inv p := by cases p; rfl

lemma sheet_ext {c : Scale} {a b : Sheet c} (h1 : a.states = b.states) (h2 : a.queries = b.queries) :
    a = b := by
  cases a; cases b; cases h1; cases h2; rfl

instance (c : Scale) : Bus (Sheet c) := Bus.equiv (sheetEquiv c)
instance (c : Scale) : Finite (Bus.Pin (Sheet c)) :=
  inferInstanceAs (Finite (Bus.Pin ((Fin (microCount c + 1) → Saved c) ×
    (BlockId c × MicroId c → ReadAt c))))
instance (c : Scale) : Ready (Sheet c) := ReadyAux.equiv (sheetEquiv c)

instance (c : Scale) : Nonempty (Challenge c) :=
  ⟨⟨fun _ => none, ⟨0, microCount_pos c⟩, Micro.clean, Micro.clean, fun _ => Micro.someRead, fun _ => false⟩⟩

lemma width_challenge_le (c : Scale) : width (Challenge c) ≤ c.h / 4 := by
  change width (Script c × BlockId c × Saved c × Saved c ×
    (MicroId c → ReadAt c) × (MicroId c → Bool)) ≤ c.h / 4
  simp only [width_prod, width_fun, width_option, width_fin, width_bool, Nat.card_fin, mul_one]
  have hdp := ScaleAux.dp_ge c
  have hdJ := ScaleAux.dJ_ge c
  have hdH := c.dH_eq
  have hS := ScaleAux.S_ge c
  have hdS := ScaleAux.dS_ge c
  have hR := ScaleAux.R_ge c
  have hR0 := ScaleAux.R0_ge c
  have hM := ScaleAux.M_ge c
  have hclog_q : Nat.clog 2 c.q ≤ c.dH := by
    rw [ScaleAux.q_pow2 c, Nat.clog_pow 2 _ (by decide)]; omega
  have hclog_max : Nat.clog 2 c.maxInputs ≤ 128 * c.dp := by
    rw [ScaleAux.maxInputs_pow2 c, Nat.clog_pow 2 _ (by decide)]
  have hclog_blen : Nat.clog 2 (bankLen c) ≤ 1 + 128 * c.dp := by
    unfold bankLen
    rw [ScaleAux.maxInputs_pow2 c, show 2 * 2 ^ (128 * c.dp) = 2 ^ (1 + 128 * c.dp) by rw [pow_add, pow_one],
      Nat.clog_pow 2 _ (by decide)]
  have hclog_mc : Nat.clog 2 (microCount c) ≤ 6 + 1 + 128 * c.dp + c.dH := by
    apply ScaleAux.clog_le_of_le_pow
    unfold microCount
    calc 64 * bankLen c * c.q / microLen c ≤ 64 * bankLen c * c.q := Nat.div_le_self _ _
      _ = 2 ^ 6 * (2 ^ 1 * 2 ^ (128 * c.dp)) * 2 ^ (c.dH - 20 * c.dp) := by
          unfold bankLen; rw [ScaleAux.maxInputs_pow2 c, ScaleAux.q_pow2 c]; ring
      _ ≤ 2 ^ 6 * (2 ^ 1 * 2 ^ (128 * c.dp)) * 2 ^ c.dH := by
          exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le c.dH (20 * c.dp)))
      _ = 2 ^ (6 + 1 + 128 * c.dp + c.dH) := by rw [← pow_add, ← pow_add, ← pow_add]; ring_nf
  have hws : width SignType = 2 := by
    change width (Option Bool) = 2
    rw [width_option, width_bool]
  rw [hws]
  have hkey : c.keyBits = 2 ^ (512 * c.dp) := by
    unfold Scale.keyBits; rw [c.p_eq, shield_eq, ← pow_mul, mul_comm]
  have hst : c.stateBits = 2 ^ (4096 * c.dp) := by
    unfold Scale.stateBits; rw [c.p_eq, shield_eq, ← pow_mul, mul_comm]
  have hblen : bankLen c = 2 ^ (1 + 128 * c.dp) := by
    unfold bankLen; rw [ScaleAux.maxInputs_pow2 c, pow_add, pow_one]
  -- Every term is <= 2^(10000*dp - 10) while c.h / 4 = 2^(10000*dp - 2)
  have hmul_ml : microLen c * (Nat.clog 2 (bankLen c) + Nat.clog 2 c.q) ≤ c.h / 16 := by
    have hlog : Nat.clog 2 (bankLen c) + Nat.clog 2 c.q ≤ 2 ^ (c.S - 4) := by
      have h1 : 1 + 128 * c.dp + c.dH ≤ c.S ^ 4 := by
        have hdJeq := c.dJ_eq
        have hdpeq := c.dp_eq
        have hS1 : 1 ≤ c.S := by omega
        have hS2 : c.S ^ 2 ≤ c.S ^ 4 := Nat.pow_le_pow_right hS1 (by decide)
        nlinarith [c.dJ_eq, c.dH_eq, hdJ]
      have h2 : c.S ^ 4 ≤ 2 ^ (c.S - 4) := by
        have h3 : 4 * Nat.clog 2 c.S ≤ c.S - 4 := by
          have : Nat.clog 2 c.S = c.dS := by rw [c.S_eq, Nat.clog_pow 2 _ (by decide)]
          omega
        calc c.S ^ 4 = (2 ^ c.dS) ^ 4 := by rw [c.S_eq]
          _ = 2 ^ (4 * c.dS) := by rw [← pow_mul, mul_comm]
          _ ≤ 2 ^ (c.S - 4) := ScaleAux.two_pow_le_two_pow_iff (by omega)
      omega
    calc microLen c * (Nat.clog 2 (bankLen c) + Nat.clog 2 c.q)
        ≤ 2 ^ (10000 * c.dp - c.S) * 2 ^ (c.S - 4) := by
          rw [microLen_pow2 c]; exact Nat.mul_le_mul_left _ hlog
      _ = 2 ^ (10000 * c.dp - 4) := by rw [← pow_add]; congr 1; omega
      _ = c.h / 16 := by
          rw [ScaleAux.h_pow2 c, show (16 : ℕ) = 2 ^ 4 by decide]
          exact (Nat.pow_div (by omega) (by decide)).symm
  have hml_le : microLen c ≤ c.h / 16 := by
    rw [microLen_pow2 c, ScaleAux.h_pow2 c, show (16 : ℕ) = 2 ^ 4 by decide,
      Nat.pow_div (by omega) (by decide)]
    exact ScaleAux.two_pow_le_two_pow_iff (by omega)
  have hrest :
      bankLen c * (Nat.clog 2 c.maxInputs + c.keyBits + 1) + Nat.clog 2 (microCount c) +
      (c.stateBits + 2) + (c.stateBits + 2) ≤ c.h / 16 := by
    have hpow : 10000 * c.dp - 4 ≥ 6000 * c.dp := by omega
    have h1 : bankLen c * (Nat.clog 2 c.maxInputs + c.keyBits + 1) ≤ 2 ^ (2000 * c.dp) := by
      have ha : Nat.clog 2 c.maxInputs + c.keyBits + 1 ≤ 2 ^ (600 * c.dp) := by
        rw [hkey]
        have : 128 * c.dp + 1 ≤ 2 ^ (512 * c.dp) := by
          have := Nat.lt_two_pow_self (n := 512 * c.dp); omega
        have : 2 ^ (512 * c.dp) + 2 ^ (512 * c.dp) = 2 ^ (512 * c.dp + 1) := by
          rw [pow_succ, mul_two]
        calc Nat.clog 2 c.maxInputs + 2 ^ (512 * c.dp) + 1
            ≤ 2 ^ (512 * c.dp) + 2 ^ (512 * c.dp) := by omega
          _ = 2 ^ (512 * c.dp + 1) := this
          _ ≤ 2 ^ (600 * c.dp) := ScaleAux.two_pow_le_two_pow_iff (by omega)
      calc bankLen c * (Nat.clog 2 c.maxInputs + c.keyBits + 1)
          ≤ 2 ^ (1 + 128 * c.dp) * 2 ^ (600 * c.dp) := by rw [hblen]; gcongr
        _ = 2 ^ (1 + 128 * c.dp + 600 * c.dp) := (pow_add 2 _ _).symm
        _ ≤ 2 ^ (2000 * c.dp) := ScaleAux.two_pow_le_two_pow_iff (by omega)
    have h2 : Nat.clog 2 (microCount c) ≤ 2 ^ (2000 * c.dp) := by
      have : 6 + 1 + 128 * c.dp + c.dH ≤ 2 ^ (2000 * c.dp) := by
        have hS1 : c.dH ≤ 2 ^ (2000 * c.dp - 1) := by
          have : c.dH = 10 * c.S ^ 2 := by rw [c.dH_eq, c.dJ_eq]
          have : 10 * c.S ^ 2 = 10 * 2 ^ (2 * c.dS) := by rw [c.S_eq, ← pow_mul, mul_comm c.dS 2]
          have h10 : 10 ≤ 2 ^ 4 := by decide
          calc c.dH = 10 * 2 ^ (2 * c.dS) := by omega
            _ ≤ 2 ^ 4 * 2 ^ (2 * c.dS) := Nat.mul_le_mul_right _ h10
            _ = 2 ^ (4 + 2 * c.dS) := (pow_add 2 _ _).symm
            _ ≤ 2 ^ (2000 * c.dp - 1) := ScaleAux.two_pow_le_two_pow_iff (by omega)
        have hlt := Nat.lt_two_pow_self (n := 2000 * c.dp - 1)
        have hpow2 : 2 ^ (2000 * c.dp - 1) + 2 ^ (2000 * c.dp - 1) = 2 ^ (2000 * c.dp) := by
          rw [← two_mul, ← pow_succ', show 2000 * c.dp - 1 + 1 = 2000 * c.dp by omega]
        omega
      omega
    have h3 : (c.stateBits + 2) + (c.stateBits + 2) ≤ 2 ^ (5000 * c.dp) := by
      rw [hst]
      have hpos : 4 ≤ 2 ^ (4096 * c.dp) := by
        calc 4 = 2 ^ 2 := by decide
          _ ≤ 2 ^ (4096 * c.dp) := ScaleAux.two_pow_le_two_pow_iff (by omega)
      calc (2 ^ (4096 * c.dp) + 2) + (2 ^ (4096 * c.dp) + 2)
          ≤ 4 * 2 ^ (4096 * c.dp) := by omega
        _ = 2 ^ (2 + 4096 * c.dp) := by rw [pow_add]; ring
        _ ≤ 2 ^ (5000 * c.dp) := ScaleAux.two_pow_le_two_pow_iff (by omega)
    have h5k : 2 ^ (2000 * c.dp) ≤ 2 ^ (5000 * c.dp) := ScaleAux.two_pow_le_two_pow_iff (by omega)
    have hfin : 3 * 2 ^ (5000 * c.dp) ≤ c.h / 16 := by
      rw [ScaleAux.h_pow2 c, show (16 : ℕ) = 2 ^ 4 by decide, Nat.pow_div (by omega) (by decide)]
      calc 3 * 2 ^ (5000 * c.dp) ≤ 2 ^ 2 * 2 ^ (5000 * c.dp) := by omega
        _ = 2 ^ (2 + 5000 * c.dp) := (pow_add 2 _ _).symm
        _ ≤ 2 ^ (10000 * c.dp - 4) := ScaleAux.two_pow_le_two_pow_iff (by omega)
    omega
  have h16 : 3 * (c.h / 16) ≤ c.h / 4 := by omega
  omega

lemma challenge_card (c : Scale) : Nat.card (Challenge c) ≤ 2 ^ (c.h / 4) :=
  (bus_card (Challenge c)).trans (ScaleAux.two_pow_le_two_pow_iff (width_challenge_le c))

variable {c}

def Sheet.play (s : Script c) (x : Shelf c) (t : Sheet c) : BlockId c → Challenge c :=
  let answers := batch x t.queries
  fun i => ⟨s, i, t.states i.castSucc, t.states i.succ,
    fun j => t.queries (i, j), fun j => answers (i, j)⟩

lemma play_gates :
    Gates (fun p : Script c × Shelf c × Sheet c => Sheet.play p.1 p.2.1 p.2.2)
      (bankLen c * c.q * c.s ^ 8) := by
  unfold Sheet.play
  let S := Script c × Shelf c × Sheet c
  let D0 := Deck.own S
  have hs : Cost D0 (fun p : S => p.1) 0 := CostAux.fst (CostAux.own S)
  have hx : Cost D0 (fun p : S => p.2.1) 0 := CostAux.fst (CostAux.snd (CostAux.own S))
  have ht : Cost D0 (fun p : S => p.2.2) 0 := CostAux.snd (CostAux.snd (CostAux.own S))
  have hte : Cost D0 (fun p : S => sheetEquiv c p.2.2) 0 := ht
  have hst : Cost D0 (fun p : S => p.2.2.states) 0 := CostAux.fst hte
  have hq : Cost D0 (fun p : S => p.2.2.queries) 0 := CostAux.snd hte
  let ansF : S → BlockId c × MicroId c → Bool := fun p => batch p.2.1 p.2.2.queries
  have hans : Cost D0 ansF
      (2 ^ (shield 80) * sortCost (Nat.card (ReadAt c) + Nat.card (BlockId c × MicroId c))
        (width (ReadAt c) + width Bool)) :=
    CostAux.le (CostAux.map (CostAux.pair hx hq) GatesAux.batch_wire) (by omega)
  have hout_inner : Cost (deckAdd D0 ansF)
      (fun (p : S) (i : BlockId c) =>
        (⟨p.1, i, p.2.2.states i.castSucc, p.2.2.states i.succ,
          fun j => p.2.2.queries (i, j), fun j => ansF p (i, j)⟩ : Challenge c)) 0 := by
    have hpi : Cost (deckAdd D0 ansF)
        (fun (p : S) (i : BlockId c) =>
          (⟨p.1, i, p.2.2.states i.castSucc, p.2.2.states i.succ,
            fun j => p.2.2.queries (i, j), fun j => ansF p (i, j)⟩ : Challenge c))
        (∑ _i : BlockId c, 0) := by
      refine CostAux.pi fun i => ?_
      change Cost (deckAdd D0 ansF)
        (fun p : S => challengeEquiv c ⟨p.1, i, p.2.2.states i.castSucc, p.2.2.states i.succ,
          fun j => p.2.2.queries (i, j), fun j => ansF p (i, j)⟩) 0
      dsimp only [challengeEquiv]
      have hq_i : Cost (deckAdd D0 ansF) (fun (p : S) (j : MicroId c) => p.2.2.queries (i, j)) 0 := by
        have h1 : Cost (deckAdd D0 ansF) (fun (p : S) (j : MicroId c) => p.2.2.queries (i, j))
            (∑ _j : MicroId c, 0) :=
          CostAux.pi fun j => CostAux.eval (CostAux.weaken hq ansF) (i, j)
        exact CostAux.le h1 (by simp)
      have ha_i : Cost (deckAdd D0 ansF) (fun (p : S) (j : MicroId c) => ansF p (i, j)) 0 := by
        have h1 : Cost (deckAdd D0 ansF) (fun (p : S) (j : MicroId c) => ansF p (i, j))
            (∑ _j : MicroId c, 0) :=
          CostAux.pi fun j => CostAux.eval (CostAux.last D0 ansF) (i, j)
        exact CostAux.le h1 (by simp)
      exact CostAux.pair (CostAux.weaken hs ansF)
        (CostAux.pair (CostAux.const _ i)
          (CostAux.pair (CostAux.eval (CostAux.weaken hst ansF) i.castSucc)
            (CostAux.pair (CostAux.eval (CostAux.weaken hst ansF) i.succ)
              (CostAux.pair hq_i ha_i))))
    exact CostAux.le hpi (by simp)
  have hout := CostAux.bind hans hout_inner
  refine CostAux.le hout ?_
  unfold sortCost
  rw [shield_eq, shield_eq, add_zero, width_prod, width_fin, width_fin, width_bool]
  have hcard1 : Nat.card (ReadAt c) = bankLen c * c.q := by
    simp [ReadAt, Position, Nat.card_prod, Nat.card_fin]
  have hcard2 : Nat.card (BlockId c × MicroId c) = 64 * bankLen c * c.q := by
    simp [BlockId, MicroId, Nat.card_prod, Nat.card_fin, microCount_mul c]
  rw [hcard1, hcard2]
  set N := bankLen c * c.q + 64 * bankLen c * c.q
  have hN : N = 65 * (bankLen c * c.q) := by ring
  have hN1 : 1 + N ≤ 66 * (bankLen c * c.q) := by
    have : 1 ≤ bankLen c * c.q := Nat.mul_pos (bankLen_pos c) (ScaleAux.q_pos c)
    omega
  have hS := ScaleAux.S_ge c
  have hdS := ScaleAux.dS_ge c
  have hdp := ScaleAux.dp_ge c
  have hdJ := ScaleAux.dJ_ge c
  have hclogN : Nat.clog 2 N ≤ 7 + 1 + 128 * c.dp + c.dH := by
    apply ScaleAux.clog_le_of_le_pow
    rw [hN]
    have h65 : 65 ≤ 2 ^ 7 := by decide
    have hbl : bankLen c = 2 ^ (1 + 128 * c.dp) := by
      unfold bankLen; rw [ScaleAux.maxInputs_pow2 c, pow_add, pow_one]
    calc 65 * (bankLen c * c.q)
        ≤ 2 ^ 7 * (2 ^ (1 + 128 * c.dp) * 2 ^ c.dH) := by
          rw [hbl, ScaleAux.q_pow2 c]
          exact Nat.mul_le_mul h65
            (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le c.dH (20 * c.dp))))
      _ = 2 ^ (7 + 1 + 128 * c.dp + c.dH) := by rw [← pow_add, ← pow_add]; ring_nf
  have hclog_bl : Nat.clog 2 (bankLen c) ≤ 1 + 128 * c.dp := by
    unfold bankLen
    rw [ScaleAux.maxInputs_pow2 c, show 2 * 2 ^ (128 * c.dp) = 2 ^ (1 + 128 * c.dp) by rw [pow_add, pow_one],
      Nat.clog_pow 2 _ (by decide)]
  have hclog_q : Nat.clog 2 c.q ≤ c.dH := by
    rw [ScaleAux.q_pow2 c, Nat.clog_pow 2 _ (by decide)]; omega
  have hSbig : 1 + Nat.clog 2 N + (Nat.clog 2 (bankLen c) + Nat.clog 2 c.q + 1) ≤ c.s := by
    have hM := ScaleAux.M_ge c
    have hR0 := ScaleAux.R0_ge c
    have hR := ScaleAux.R_ge c
    have h1 : 1 + Nat.clog 2 N + (Nat.clog 2 (bankLen c) + Nat.clog 2 c.q + 1) ≤ c.S ^ 4 := by
      have hS1 : 1 ≤ c.S := by omega
      have hS2 : c.S ^ 2 ≤ c.S ^ 4 := Nat.pow_le_pow_right hS1 (by decide)
      nlinarith [c.dJ_eq, c.dH_eq, hdJ]
    rw [c.s_eq]
    calc _ ≤ c.S ^ 4 := h1
      _ = 2 ^ (4 * c.dS) := by rw [c.S_eq, ← pow_mul, mul_comm]
      _ ≤ 2 ^ c.S := ScaleAux.two_pow_le_two_pow_iff (by omega)
  have h1log : 1 + Nat.clog 2 N ≤ c.s := by omega
  have hconst : 2 ^ 80 * 2 ^ 64 * 66 ≤ c.s ^ 5 := by
    rw [c.s_eq, ← pow_mul]
    have h1 : 2 ^ 80 * 2 ^ 64 * 66 ≤ 2 ^ 152 := by norm_num
    have h2 : 152 ≤ c.S * 5 := by
      have := ScaleAux.M_ge c; have := ScaleAux.R0_ge c; have := ScaleAux.R_ge c; omega
    exact h1.trans (ScaleAux.two_pow_le_two_pow_iff h2)
  calc 2 ^ 80 * (2 ^ 64 * (1 + N) * (1 + Nat.clog 2 N) ^ 2 *
        (1 + Nat.clog 2 N + (Nat.clog 2 (bankLen c) + Nat.clog 2 c.q + 1)))
      ≤ 2 ^ 80 * (2 ^ 64 * (66 * (bankLen c * c.q)) * c.s ^ 2 * c.s) := by gcongr
    _ = (bankLen c * c.q) * ((2 ^ 80 * 2 ^ 64 * 66) * c.s ^ 3) := by ring
    _ ≤ (bankLen c * c.q) * (c.s ^ 5 * c.s ^ 3) := by gcongr
    _ = bankLen c * c.q * c.s ^ 8 := by ring

def Sheet.Won (k : Keypad c) (s : Script c) (x : Shelf c) (t : Sheet c) : Prop :=
  t.states 0 = Micro.clean ∧ ∀ i, k (t.play s x i) = true

def Sheet.sign (t : Sheet c) := (t.states (Fin.last _)).2

def Keypad.Opens (k : Keypad c) (d : c.Dictionary) : Prop :=
  ∀ s : Script c, Script.fits s → ∀ x, ∃ t : Sheet c,
    (∀ t' : Sheet c, Sheet.Won k s x t' ↔ t' = t) ∧ Sheet.sign t = Script.value s d x

namespace Micro

variable (b : Script c → Program c)

def path (s : Script c) (x : Shelf c) : Sheet c :=
  ⟨fun i => state (b s) x clean (i.val * microLen c),
    fun ij =>
      let n := ij.1.val * microLen c + ij.2.val
      (b s n).ask (state (b s) x clean n)⟩

def table : Keypad c :=
  fun h => decide (∃ x, h = (path b h.script x).play h.script x h.block)

lemma block_next (s : Script c) (x : Shelf c) (t : Sheet c) (i : BlockId c)
    (pass : table b (t.play s x i) = true)
    (at_i : t.states i.castSucc = (path b s x).states i.castSucc) :
    t.states i.succ = (path b s x).states i.succ ∧
      ∀ j, t.queries (i, j) = (path b s x).queries (i, j) := by
  obtain ⟨y, he⟩ := of_decide_eq_true pass
  let f := state (b s)
  let a := i.val * microLen c
  have h0 : f x clean a = f y clean a := at_i.symm.trans (congrArg Challenge.before he)
  have hq (j : MicroId c) : t.queries (i, j) =
      (b s (a + j.val)).ask (f y clean (a + j.val)) :=
    congrFun (congrArg Challenge.questions he) j
  have ha (j : MicroId c) : x (t.queries (i, j)) =
      y ((b s (a + j.val)).ask (f y clean (a + j.val))) :=
    congrFun (congrArg Challenge.answers he) j
  have hst (j) (hj : j ≤ microLen c) : f x clean (a + j) = f y clean (a + j) := by
    induction j with
    | zero => exact h0
    | succ j ih =>
      dsimp [f] at ih ⊢
      rw [← Nat.add_assoc, state, state, ih (by omega)]
      exact BitOp.congr _ x y _ (by simpa only [hq] using ha ⟨j, hj⟩)
  constructor
  · refine (congrArg Challenge.afterState he).trans ?_
    change f y clean ((i.val + 1) * _) = f x clean ((i.val + 1) * _)
    rw [Nat.succ_mul]
    exact (hst _ le_rfl).symm
  · intro j
    rw [hq, ← hst _ j.isLt.le]; rfl

lemma won_iff (s : Script c) (x : Shelf c) (t : Sheet c) :
    Sheet.Won (table b) s x t ↔ t = path b s x := by
  constructor
  · rintro ⟨ht, h⟩
    have e (j) : t.states j = (path b s x).states j := by
      induction j using Fin.induction with
      | zero => simp [ht, path, state]
      | succ i ih => exact (block_next b s x t i (h i) ih).1
    exact sheet_ext (funext e) (funext fun ij =>
      (block_next b s x t ij.1 (h ij.1) (e _)).2 ij.2)
  · rintro rfl
    exact ⟨by simp [path, state], fun _ => decide_eq_true ⟨x, rfl⟩⟩

end Micro

lemma keypad (d : c.Dictionary) : ∃ k : Keypad c, Keypad.Opens k d := by
  obtain ⟨b, e⟩ := Micro.findProgram d (blockBudget c)
  exact ⟨Micro.table b, fun s fs x => ⟨Micro.path b s x, Micro.won_iff b s x, e s fs x⟩⟩

end Blocks
end ScaleDeploy
end Conjectures.Bsd.FlatsIndstepDeployApiV1
