import Mathlib
import Conjectures.Bsd.FlatsIndstepDiagCloseV1.M09DiagClausesNetSlideCompile

/-!
Diag Parallel (SIMD bitonic sort + window doubling) and Gather for `FlatsIndstepDiagCloseV1`.
Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0),
`OAI/NumberTheory/HeckeWeil/Flats/Diag/{Parallel,Gather}.lean`.
-/

noncomputable section

namespace Conjectures.Bsd.FlatsIndstepDiagCloseV1

open scoped Classical
open Conjectures.Bsd.ShaFlatsIndstepV1

namespace Diag

/-! ### Parallel (`Diag/Parallel.lean`) -/

namespace Parallel

open Bitonic

abbrev Cell (c : Scale) (r : ℕ) := Fin (2 ^ (r + c.dH))

def pack (c : Scale) (r : ℕ) : Pos r × c.Lane ≃ Cell c r :=
  ((Equiv.prodCongr (.refl _) (laneCode c)).trans finProdFinEquiv).trans
    (finCongr (by rw [pow_add, ← c.H_eq]))

lemma pack_lt {c : Scale} {r : ℕ} {i j : Pos r} (h : i < j) (l d : c.Lane) :
    pack c r (i, l) < pack c r (j, d) := by
  change (laneCode c l).val + c.H * i.val < (laneCode c d).val + c.H * j.val
  have t := Nat.mul_le_mul_left c.H (show i.val + 1 ≤ j.val from h)
  rw [Nat.mul_succ] at t; omega

lemma packBit {c : Scale} {r : ℕ} (i : Pos r) (l : c.Lane) (j : ℕ) :
    (pack c r (i, l)).val.testBit j =
      if j < c.dH then (laneCode c l).val.testBit j else i.val.testBit (j - c.dH) := by
  have h : (laneCode c l).val < 2 ^ c.dH := by rw [← c.H_eq]; exact Fin.isLt _
  have v : (pack c r (i, l)).val = 2 ^ c.dH * i.val + (laneCode c l).val := by
    rw [← c.H_eq, Nat.add_comm (c.H * _)]; rfl
  rw [v, Nat.testBit_two_pow_mul_add _ h]

lemma peer_pack {c : Scale} {r : ℕ} (p : Pass (r + c.dH)) (i : Pos r) :
    ∃ (j : Pos r) (d : c.Lane), ∀ l, p.peer (pack c r (i, l)) = pack c r (j, l + d) := by
  obtain ⟨⟨k, d⟩, eq⟩ := (pack c r).surjective p.mask
  refine ⟨⟨_, Nat.xor_lt_two_pow i.isLt k.isLt⟩, d, fun l => Fin.ext (Nat.eq_of_testBit_eq ?_)⟩
  intro b
  simp [Pass.peer, ← eq, packBit, laneAdd]
  split <;> rfl

def place {c : Scale} {r : ℕ} {σ : Type} (i : Pos r) (s : σ × c.Lane) : Cell c r :=
  pack c r (i, s.2)

lemma place_cost {c : Scale} {r : ℕ} {σ : Type} {D : Deck (σ × c.Lane)} [Slides D] (i : Pos r) :
    Cost D (place i) 0 := by
  apply CostAux.zero_send
  intro j
  change Fin (Nat.clog 2 (2 ^ (r + c.dH))) at j
  change Cost D (fun s => (pack c r (i, s.2)).val.testBit j.val) 0
  have h1 : Cost D (fun s => if j.val < c.dH then (pid s).val.testBit j.val else i.val.testBit (j.val - c.dH)) 0 := by
    by_cases hj : j.val < c.dH
    · simp only [hj, ite_true]
      have hpid : Cost D (fun s => (pid s).val) 0 := CostAux.fin_val (Slides.pid_cost (D := D))
      have htb := CostAux.map hpid (GatesAux.testBit j.val)
      exact CostAux.le htb (by omega)
    · simp only [hj, ite_false]
      exact CostAux.const D _
  exact CostAux.congr h1 (fun s => (packBit i s.2 j.val).symm)

def slab {c : Scale} {r : ℕ} {σ α : Type} (x : σ → Cell c r → α) (s : σ × c.Lane) (i : Pos r) : α :=
  x s.1 (place i s)

lemma pass_cost {c : Scale} {r : ℕ} {σ α : Type} {D : Deck (σ × c.Lane)} [Slides D]
    [Bus α] [Finite (Bus.Pin α)]
    {x : σ → Cell c r → α} {le : α → α → Prop} {k m : ℕ}
    (p : Pass (r + c.dH)) (cmp : Gates (fun q : α × α => le q.1 q.2) m)
    (h : Cost D (slab x) k) :
    Cost D (slab fun s => p.step le (x s))
      (k + 65536 * 2 ^ r * (1 + m + width α)) := by
  refine CostAux.bind h ?_
  let D1 := deckAdd D (slab x)
  choose j d eq using peer_pack p
  have hpi : Cost D1 (fun (s : σ × c.Lane) (i : Pos r) =>
      let a := slab x s i
      let b := slide (d i) (fun t => slab x t (j i)) s
      if (if p.high (place i s) then le b a else le a b) then a else b)
      (∑ _i : Pos r, 65536 * (1 + m + width α)) := by
    refine CostAux.pi fun i => ?_
    have ha : Cost D1 (fun s => slab x s i) 0 := CostAux.eval (CostAux.last D (slab x)) i
    have hb : Cost D1 (fun s => slide (d i) (fun t => slab x t (j i)) s) (width α) := by
      have h1 := slide_cost (D := D1) (d i) (CostAux.eval (CostAux.last D (slab x)) (j i))
      exact CostAux.le h1 (by omega)
    have hhi : Cost D1 (fun s => p.high (place i s) = true) 0 := by
      have hp0 := CostAux.fin_val (place_cost (D := D1) i)
      have htb := CostAux.map hp0 (GatesAux.testBit p.bit)
      exact CostAux.le (CostAux.map htb GatesAux.true_eq) (by omega)
    have hba := CostAux.map (CostAux.pair hb ha) cmp
    have hab := CostAux.map (CostAux.pair ha hb) cmp
    have hcond := CostAux.itePin hhi hba hab
    have hres := CostAux.itePin hcond ha hb
    rw [width_prop] at hres
    exact CostAux.le hres (by omega)
  have hbound : (∑ _i : Pos r, 65536 * (1 + m + width α)) ≤ 65536 * 2 ^ r * (1 + m + width α) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    exact le_of_eq (by ring)
  refine CostAux.congr (CostAux.le hpi hbound) ?_
  intro s; funext i; simp only [slab, Pass.step, slide, place, eq]
  by_cases hp : p.high (pack c r (i, s.2)) = true <;> simp [hp]

lemma run_cost {c : Scale} {r : ℕ} {σ α : Type} {D : Deck (σ × c.Lane)} [Slides D]
    [Bus α] [Finite (Bus.Pin α)]
    {x : σ → Cell c r → α} {le : α → α → Prop} {k m : ℕ}
    (ps : List (Pass (r + c.dH)))
    (cmp : Gates (fun q : α × α => le q.1 q.2) m) (h : Cost D (slab x) k) :
    Cost D (slab fun s => act ps le (x s))
      (k + ps.length * (65536 * 2 ^ r * (1 + m + width α))) := by
  induction ps generalizing k x with
  | nil => simpa [act]
  | cons p ps ih =>
    rw [List.length_cons, Nat.add_comm ps.length, add_mul, one_mul, ← add_assoc]
    exact ih (pass_cost p cmp h)

lemma reorder_cost {c : Scale} {r : ℕ} {σ α β : Type} {D : Deck (σ × c.Lane)} [Slides D]
    [LinearOrder α] [Bus α] [Finite (Bus.Pin α)] [Bus β] [Finite (Bus.Pin β)]
    {m k k' : ℕ}
    {x : σ → Cell c r → α} {y : σ → Cell c r → β}
    (cmp : Gates (fun q : α × α => q.1 ≤ q.2) m)
    (hx : Cost D (slab x) k) (hy : Cost D (slab y) k') :
    Cost D (slab fun s => reorder (x s) (y s))
      (k + (k' + 2 ^ shield 96 * 2 ^ r * (1 + r + c.dH) ^ 2 * (1 + m + width α + width β + r + c.dH))) := by
  refine CostAux.bind hx (CostAux.bind (CostAux.weaken hy (slab x)) ?_)
  let D' := deckAdd (deckAdd D (slab x)) (slab y)
  have hx' : Cost D' (slab x) 0 := CostAux.weaken (CostAux.last D (slab x)) (slab y)
  have hy' : Cost D' (slab y) 0 := CostAux.last (deckAdd D (slab x)) (slab y)
  let i : Cell c r := ⟨0, pow_pos (by decide : 0 < 2) _⟩
  have h : Cost D' (slab (r := r) fun s => packet i (x s) (y s)) 0 := by
    have hpi : Cost D' (fun (s : σ × c.Lane) (j : Pos r) => (false, slab x s j, place j s, slab y s j))
        (∑ _j : Pos r, 0) :=
      CostAux.pi fun j =>
        CostAux.pair (CostAux.const D' false)
          (CostAux.pair (CostAux.eval hx' j)
            (CostAux.pair (place_cost (D := D') j) (CostAux.eval hy' j)))
    exact CostAux.congr (CostAux.le hpi (by simp)) (fun _ => funext fun _ => by simp [slab, packet])
  let out (s : σ) := route (h := r + c.dH) i (x s) (y s)
  have hrun := run_cost (D := D') (le := fun a b => key a ≤ key b) (network (r + c.dH))
    (key_cmp (n := 2 ^ (r + c.dH)) (β := β) cmp) h
  change Cost D' (slab out) _ at hrun
  have hout_inner : Cost (deckAdd D' (slab out)) (slab fun s => reorder (x s) (y s)) 0 := by
    have hpi : Cost (deckAdd D' (slab out)) (fun (s : σ × c.Lane) (j : Pos r) => (slab out s j).2.2.2)
        (∑ _j : Pos r, 0) :=
      CostAux.pi fun j => CostAux.snd (CostAux.snd (CostAux.snd (CostAux.eval (CostAux.last D' (slab out)) j)))
    exact CostAux.congr (CostAux.le hpi (by simp)) (fun s => funext fun j =>
      route_data (h := r + c.dH) le_rfl i (x s.1) (y s.1) (place j s))
  have htot := CostAux.bind hrun hout_inner
  refine CostAux.le htot ?_
  rw [shield_eq, zero_add, add_zero]
  have hlen : (network (r + c.dH)).length ≤ (1 + r + c.dH) ^ 2 := by
    calc (network (r + c.dH)).length ≤ (r + c.dH) ^ 2 := length_network
      _ ≤ (1 + r + c.dH) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hclog : Nat.clog 2 (2 ^ (r + c.dH)) = r + c.dH := Nat.clog_pow 2 _ (by decide)
  have hwItem : width (Item (2 ^ (r + c.dH)) α β) = 1 + width α + (r + c.dH) + width β := by
    simp only [Item, width_prod, width_bool, width_fin, hclog]; omega
  rw [hclog, hwItem]
  have hterm : 1 + 2 ^ 24 * (1 + m + width α + (r + c.dH)) + (1 + width α + (r + c.dH) + width β) ≤
      2 ^ 30 * (1 + m + width α + width β + r + c.dH) := by omega
  calc (network (r + c.dH)).length *
        (65536 * 2 ^ r * (1 + 2 ^ 24 * (1 + m + width α + (r + c.dH)) + (1 + width α + (r + c.dH) + width β)))
      ≤ (1 + r + c.dH) ^ 2 * (65536 * 2 ^ r * (2 ^ 30 * (1 + m + width α + width β + r + c.dH))) := by
        gcongr
    _ = (65536 * 2 ^ 30) * 2 ^ r * (1 + r + c.dH) ^ 2 * (1 + m + width α + width β + r + c.dH) := by ring
    _ ≤ 2 ^ 96 * 2 ^ r * (1 + r + c.dH) ^ 2 * (1 + m + width α + width β + r + c.dH) := by
        gcongr; norm_num

lemma cellCmp {c : Scale} {r : ℕ} :
    Gates (fun q : Cell c r × Cell c r => q.1 ≤ q.2) (2 ^ shield 32 * (1 + r + c.dH)) := by
  have h1 := GatesAux.fin_le (n := 2 ^ (r + c.dH))
  rw [Nat.clog_pow 2 _ (by decide)] at h1
  exact CostAux.le h1 (by rw [shield_eq]; omega)

/-! ### Parallel forward fill -/

private def Covers {n : ℕ} {α : Type} (x y : Fin n → Option α) (d : ℕ) : Prop :=
  ∀ i, fill x i =
    if (y i).isSome ∨ i.val < d then y i else fill x ⟨i.val - d, by omega⟩

private lemma covers_one {n : ℕ} {α : Type} (x : Fin n → Option α) : Covers x x 1 := by
  cases n
  · exact fun i => Fin.elim0 i
  intro i
  cases i using Fin.cases with
  | zero =>
    rw [ite_eq_left (Or.inr (by simp))]
    simp only [fill]; rw [run_succ]
    cases h : x 0 <;> simp [run_zero]
  | succ j =>
    simp [fill]
    rw [run_succ]; rfl

private def widenFill {n : ℕ} {α : Type} (d : Fin n) (y : Fin n → Option α) (i : Fin n) : Option α :=
  if (y i).isSome ∨ i < d then y i else y (i - d)

private lemma Covers.widen {n : ℕ} {α : Type} {x y : Fin n → Option α} {d : Fin n}
    (h : Covers x y d) : Covers x (widenFill d y) (d.val * 2) := by
  intro i
  rw [h i]
  split
  · rename_i hi
    rw [← Fin.lt_def] at hi
    rw [widenFill, ite_eq_left hi, ite_eq_left (hi.imp_right fun _ => by omega)]
  rename_i hi
  rw [← Fin.lt_def] at hi
  have e := Fin.sub_val_of_le (show d ≤ i by omega)
  rw [widenFill, ite_eq_right hi,
      show (⟨i.val - d.val, by omega⟩ : Fin n) = i - d from Fin.ext e.symm, h (i - d)]
  simp only [show (i - d).val < d.val ↔ i.val < d.val * 2 by omega,
    show (⟨(i - d).val - d.val, by omega⟩ : Fin n) = ⟨i.val - d.val * 2, by omega⟩ from
      Fin.ext (by simp; omega)]

private def widenPrice (c : Scale) (r : ℕ) (α : Type) [Bus α] :=
  2 ^ shield 200 * 2 ^ r * (1 + r + c.dH) ^ 2 * (1 + r + c.dH + width α)

private lemma widen_cost {c : Scale} {r : ℕ} {σ α : Type}
    [Bus α] [Finite (Bus.Pin α)] {D : Deck (σ × c.Lane)} [Slides D]
    {x : σ → Cell c r → Option α} {k : ℕ}
    (d : Cell c r) (hx : Cost D (slab x) k) :
    Cost D (slab fun s => widenFill d (x s)) (k + widenPrice c r α) := by
  refine CostAux.bind hx ?_
  let D1 := deckAdd D (slab x)
  let key (_s : σ) (i : Cell c r) := i + d
  have hk : Cost D1 (slab key) (2 ^ r * (2 ^ 16 * (1 + r + c.dH))) := by
    have hpi : Cost D1 (slab key) (∑ _i : Pos r, 2 ^ 16 * (1 + r + c.dH)) := by
      refine CostAux.pi fun i => ?_
      have h1 := CostAux.map (CostAux.pair (place_cost (D := D1) i) (CostAux.const D1 d))
        (GatesAux.finAdd (n := 2 ^ (r + c.dH)))
      rw [Nat.clog_pow 2 _ (by decide), shield_eq] at h1
      exact CostAux.le h1 (by omega)
    refine CostAux.le hpi ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, le_rfl]
  let y (s : σ) := reorder (key s) (x s)
  have he s i : y s i = x s (i - d) := by
    change x s ((Tuple.sort (Equiv.addRight d)) i) = _
    rw [Tuple.sort_perm]
    simp [sub_eq_add_neg]
  have hy := reorder_cost (D := D1) cellCmp hk (CostAux.last D (slab x))
  change Cost D1 (slab y) _ at hy
  let D2 := deckAdd D1 (slab y)
  have hout : Cost D2 (slab fun s => widenFill d (x s))
      (2 ^ r * (2 ^ 16 * (1 + r + c.dH + width α))) := by
    have hpi : Cost D2 (fun (s : σ × c.Lane) (i : Pos r) =>
        if (slab x s i).isSome ∨ place i s < d then slab x s i else slab y s i)
        (∑ _i : Pos r, 2 ^ 16 * (1 + r + c.dH + width α)) := by
      refine CostAux.pi fun i => ?_
      have hxi : Cost D2 (fun s => slab x s i) 0 :=
        CostAux.eval (CostAux.weaken (CostAux.last D (slab x)) (slab y)) i
      have hyi : Cost D2 (fun s => slab y s i) 0 :=
        CostAux.eval (CostAux.last D1 (slab y)) i
      have his : Cost D2 (fun s => (slab x s i).isSome = true) 0 :=
        CostAux.map (CostAux.map hxi GatesAux.isSome) GatesAux.true_eq
      have hlt : Cost D2 (fun s => place i s < d) (128 * (1 + r + c.dH)) := by
        have h1 := CostAux.map (CostAux.pair (place_cost (D := D2) i) (CostAux.const D2 d))
          (GatesAux.fin_lt (n := 2 ^ (r + c.dH)))
        rw [Nat.clog_pow 2 _ (by decide)] at h1
        exact CostAux.le h1 (by omega)
      have hor := CostAux.map (CostAux.pair his hlt) GatesAux.orProp
      have hite := CostAux.itePin hor hxi hyi
      rw [width_option] at hite
      exact CostAux.le hite (by omega)
    have hle : (∑ _i : Pos r, 2 ^ 16 * (1 + r + c.dH + width α)) ≤
        2 ^ r * (2 ^ 16 * (1 + r + c.dH + width α)) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, le_rfl]
    exact CostAux.congr (CostAux.le hpi hle) (fun _ => funext fun _ => by simp only [slab, widenFill, he])
  refine CostAux.le (CostAux.bind hy hout) ?_
  unfold widenPrice
  rw [shield_eq, shield_eq, shield_eq, width_fin, width_option, Nat.clog_pow 2 _ (by decide), zero_add]
  set M := 1 + r + c.dH
  set W := 1 + r + c.dH + width α
  have hM0 : 1 ≤ M := by omega
  have hW0 : 1 ≤ W := by omega
  have hM1 : 1 ≤ M ^ 2 := by nlinarith
  have h1 : 2 ^ r * (2 ^ 16 * M) ≤ 2 ^ 16 * (2 ^ r * M ^ 2 * W) := by
    have : M ≤ M ^ 2 * W := by nlinarith
    calc 2 ^ r * (2 ^ 16 * M) = 2 ^ 16 * (2 ^ r * M) := by ring
      _ ≤ 2 ^ 16 * (2 ^ r * (M ^ 2 * W)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ this)
      _ = 2 ^ 16 * (2 ^ r * M ^ 2 * W) := by ring
  have h2 : 2 ^ 96 * 2 ^ r * M ^ 2 * (1 + 2 ^ 32 * M + (r + c.dH) + (width α + 1) + r + c.dH) ≤
      2 ^ 132 * (2 ^ r * M ^ 2 * W) := by
    have hinner : 1 + 2 ^ 32 * M + (r + c.dH) + (width α + 1) + r + c.dH ≤ 2 ^ 36 * W := by omega
    calc _ ≤ 2 ^ 96 * 2 ^ r * M ^ 2 * (2 ^ 36 * W) := Nat.mul_le_mul_left _ hinner
      _ = (2 ^ 96 * 2 ^ 36) * (2 ^ r * M ^ 2 * W) := by ring
      _ = 2 ^ 132 * (2 ^ r * M ^ 2 * W) := by norm_num
  have h3 : 2 ^ r * (2 ^ 16 * W) ≤ 2 ^ 16 * (2 ^ r * M ^ 2 * W) := by
    have : W ≤ M ^ 2 * W := Nat.le_mul_of_pos_left _ hM1
    calc 2 ^ r * (2 ^ 16 * W) = 2 ^ 16 * (2 ^ r * W) := by ring
      _ ≤ 2 ^ 16 * (2 ^ r * (M ^ 2 * W)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ this)
      _ = 2 ^ 16 * (2 ^ r * M ^ 2 * W) := by ring
  calc _ ≤ (2 ^ 16 + 2 ^ 132 + 2 ^ 16) * (2 ^ r * M ^ 2 * W) := by nlinarith
    _ ≤ 2 ^ 200 * (2 ^ r * M ^ 2 * W) := by gcongr; norm_num
    _ = 2 ^ 200 * 2 ^ r * M ^ 2 * W := by ring

private lemma fill_cost {c : Scale} {r : ℕ} {σ α : Type}
    [Bus α] [Finite (Bus.Pin α)] {D : Deck (σ × c.Lane)} [Slides D]
    {x : σ → Cell c r → Option α} {k : ℕ}
    (hx : Cost D (slab x) k) :
    Cost D (slab fun s => fill (x s)) (k + (r + c.dH) * widenPrice c r α) := by
  have aux (t : ℕ) (ht : t ≤ r + c.dH) :
      ∃ y, Cost D (slab y) (k + t * widenPrice c r α) ∧ ∀ s, Covers (x s) (y s) (2 ^ t) := by
    induction t with
    | zero => simpa using (show ∃ y, Cost D (slab y) k ∧ ∀ s, Covers (x s) (y s) 1 from
        ⟨_, hx, fun s => covers_one (x s)⟩)
    | succ t ih =>
      let d : Cell c r := ⟨2 ^ t, Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)⟩
      obtain ⟨y, hy, h⟩ := ih (by omega)
      rw [Nat.succ_mul, ← add_assoc, pow_succ]
      exact ⟨_, widen_cost d hy, fun s => Covers.widen (d := d) (h s)⟩
  obtain ⟨y, hy, h⟩ := aux _ le_rfl
  refine CostAux.congr hy fun s => funext fun i => ?_
  dsimp only [slab]
  rw [h, ite_eq_left (.inr (Fin.isLt _))]

def deliverPrice (c : Scale) (r w : ℕ) :=
  2 ^ shield 256 * 2 ^ r * (1 + r + c.dH) ^ 3 * (1 + r + c.dH + w)

lemma deliver_cost {c : Scale} {r : ℕ} {σ α β : Type}
    [Bus α] [Finite (Bus.Pin α)] [Bus β] [Finite (Bus.Pin β)] [LinearOrder β]
    {D : Deck (σ × c.Lane)} [Slides D]
    {key : σ → Cell c r → β} {x : σ → Cell c r → Option α} {k k' m : ℕ}
    (cmp : Gates (fun q : β × β => q.1 ≤ q.2) m)
    (hk : Cost D (slab key) k') (hx : Cost D (slab x) k) :
    Cost D (slab fun s => deliver (key s) (x s))
      (256 * (k + k' + deliverPrice c r (m + width α + width β))) := by
  have hid : Cost D (slab fun _ (i : Cell c r) => i) 0 := by
    have hpi : Cost D (slab fun _ (i : Cell c r) => i) (∑ _j : Pos r, 0) :=
      CostAux.pi fun j => place_cost (D := D) j
    exact CostAux.le hpi (by simp)
  have h1 := reorder_cost cellCmp (reorder_cost cmp hk hid) (fill_cost (reorder_cost cmp hk hx))
  refine CostAux.le h1 ?_
  unfold deliverPrice widenPrice
  rw [shield_eq, shield_eq, shield_eq, shield_eq, width_fin, width_option,
    Nat.clog_pow 2 _ (by decide), zero_add]
  set M := 1 + r + c.dH
  set W := 1 + r + c.dH + (m + width α + width β)
  have hM1 : 1 ≤ M := by omega
  have hA : 2 ^ 96 * 2 ^ r * M ^ 2 * (1 + m + width β + (r + c.dH) + r + c.dH) ≤
      2 ^ 100 * (2 ^ r * M ^ 3 * W) := by
    have h1' : 1 + m + width β + (r + c.dH) + r + c.dH ≤ 4 * W := by omega
    have hM23 : M ^ 2 ≤ M ^ 3 := Nat.pow_le_pow_right hM1 (by decide)
    calc _ ≤ 2 ^ 96 * 2 ^ r * M ^ 3 * (4 * W) := by gcongr
      _ = 2 ^ 98 * (2 ^ r * M ^ 3 * W) := by ring
      _ ≤ 2 ^ 100 * (2 ^ r * M ^ 3 * W) := by gcongr; norm_num
  have hB : 2 ^ 96 * 2 ^ r * M ^ 2 * (1 + m + width β + (width α + 1) + r + c.dH) ≤
      2 ^ 100 * (2 ^ r * M ^ 3 * W) := by
    have h1' : 1 + m + width β + (width α + 1) + r + c.dH ≤ 4 * W := by omega
    have hM23 : M ^ 2 ≤ M ^ 3 := Nat.pow_le_pow_right hM1 (by decide)
    calc _ ≤ 2 ^ 96 * 2 ^ r * M ^ 3 * (4 * W) := by gcongr
      _ = 2 ^ 98 * (2 ^ r * M ^ 3 * W) := by ring
      _ ≤ 2 ^ 100 * (2 ^ r * M ^ 3 * W) := by gcongr; norm_num
  have hC : (r + c.dH) * (2 ^ 200 * 2 ^ r * M ^ 2 * (M + width α)) ≤
      2 ^ 200 * (2 ^ r * M ^ 3 * W) := by
    have h1' : r + c.dH ≤ M := by omega
    have h2' : M + width α ≤ W := by omega
    calc _ ≤ M * (2 ^ 200 * 2 ^ r * M ^ 2 * W) := by gcongr
      _ = 2 ^ 200 * (2 ^ r * M ^ 3 * W) := by ring
  have hD : 2 ^ 96 * 2 ^ r * M ^ 2 * (1 + 2 ^ 32 * M + (r + c.dH) + (width α + 1) + r + c.dH) ≤
      2 ^ 134 * (2 ^ r * M ^ 3 * W) := by
    have h1' : 1 + 2 ^ 32 * M + (r + c.dH) + (width α + 1) + r + c.dH ≤ 2 ^ 38 * W := by omega
    have hM23 : M ^ 2 ≤ M ^ 3 := Nat.pow_le_pow_right hM1 (by decide)
    calc _ ≤ 2 ^ 96 * 2 ^ r * M ^ 3 * (2 ^ 38 * W) := by gcongr
      _ = 2 ^ 134 * (2 ^ r * M ^ 3 * W) := by ring
  have hsum : 2 ^ 100 + 2 ^ 100 + 2 ^ 200 + 2 ^ 134 ≤ 256 * 2 ^ 256 := by norm_num
  set X := 2 ^ r * M ^ 3 * W
  have hfinal :
      2 ^ 100 * X + 2 ^ 100 * X + 2 ^ 200 * X + 2 ^ 134 * X ≤
      256 * (2 ^ 256 * X) := by
    have hring : 2 ^ 100 * X + 2 ^ 100 * X + 2 ^ 200 * X + 2 ^ 134 * X =
        (2 ^ 100 + 2 ^ 100 + 2 ^ 200 + 2 ^ 134) * X := by ring
    rw [hring]
    calc _ ≤ (256 * 2 ^ 256) * X := Nat.mul_le_mul_right _ hsum
      _ = 256 * (2 ^ 256 * X) := by ring
  have h256 : 256 * (k + k' + 2 ^ 256 * 2 ^ r * M ^ 3 * W) = 256 * k + 256 * k' + 256 * (2 ^ 256 * X) := by
    simp only [X]; ring
  rw [h256]
  omega

end Parallel

/-! ### Gather (`Diag/Gather.lean`) -/

def gather {c : Scale} {σ ι κ α : Type} (data : σ × c.Lane → ι → α) (s : σ × c.Lane)
    (req : κ → ι × Fin c.H) (i : κ) : α :=
  data (s.1, (laneCode c).symm (req i).2) (req i).1

def gatherPrice (c : Scale) (n w : ℕ) :=
  2 ^ shield 400 * (1 + n) * (1 + c.dH + Nat.clog 2 n) ^ 3 * (1 + c.dH + Nat.clog 2 n + w)

lemma gather_cost {c : Scale} {σ ι κ α : Type}
    [Bus ι] [Finite (Bus.Pin ι)] [Finite ι] [Finite κ] [Bus α] [Finite (Bus.Pin α)]
    {D : Deck (σ × c.Lane)} [Slides D]
    {data : σ × c.Lane → ι → α} {req : σ × c.Lane → κ → ι × Fin c.H} {k k' : ℕ}
    (hd : Cost D data k) (hr : Cost D req k') :
    Cost D (fun s => gather data s (req s))
      (k + (k' + gatherPrice c (Nat.card ι + Nat.card κ) (width ι + width α))) := by
  open Parallel Bitonic in
  refine CostAux.bind hd (CostAux.bind (CostAux.weaken hr data) ?_)
  let D2 := deckAdd (deckAdd D data) req
  have hd2 : Cost D2 data 0 := CostAux.weaken (CostAux.last D data) req
  have hr2 : Cost D2 req 0 := CostAux.last (deckAdd D data) req
  let n := Nat.card ι
  let m := Nat.card κ
  let r := Nat.clog 2 (n + m)
  have size : n + m ≤ 2 ^ r := Nat.le_pow_clog (by decide : 1 < 2) _
  let a : ι ≃ Fin n := Finite.equivFin _
  let b : κ ≃ Fin m := Finite.equivFin _
  let L := width (ι × Fin c.H)
  let keyRow (s : σ × c.Lane) (i : Pos r) : Fin (2 ^ L) :=
    if h : i.val < n then serial (a.symm ⟨_, h⟩, pid s)
    else if h' : i.val - n < m then serial (req s (b.symm ⟨_, h'⟩)) else 0
  let valRow (s : σ × c.Lane) (i : Pos r) :=
    if h : i.val < n then some (data s (a.symm ⟨_, h⟩)) else none
  let key t j := keyRow (t, ((pack c r).symm j).2) ((pack c r).symm j).1
  let val t j := valRow (t, ((pack c r).symm j).2) ((pack c r).symm j).1
  have kp t i l : key t (pack c r (i, l)) = keyRow (t, l) i := by simp [key]
  have vp t i l : val t (pack c r (i, l)) = valRow (t, l) i := by simp [val]
  have kc : Cost D2 (slab key) 0 := by
    have hpi : Cost D2 keyRow (∑ _i : Pos r, 0) := by
      refine CostAux.pi fun i => ?_
      by_cases h1 : i.val < n
      · simp only [keyRow, dite_eq_left h1]
        have hpair : Cost D2 (fun s => (a.symm ⟨i.val, h1⟩, pid s)) 0 :=
          CostAux.pair (CostAux.const D2 _) (Slides.pid_cost (D := D2))
        exact CostAux.le (CostAux.map hpair GatesAux.serial_wire) (by omega)
      · simp only [keyRow, dite_eq_right h1]
        by_cases h2 : i.val - n < m
        · simp only [dite_eq_left h2]
          exact CostAux.le (CostAux.map (CostAux.eval hr2 (b.symm ⟨i.val - n, h2⟩)) GatesAux.serial_wire) (by omega)
        · simp only [dite_eq_right h2]
          exact CostAux.const D2 0
    exact CostAux.congr (CostAux.le hpi (by simp)) (fun _ => funext fun _ => (kp ..).symm)
  have vc : Cost D2 (slab val) 0 := by
    have hpi : Cost D2 valRow (∑ _i : Pos r, 0) := by
      refine CostAux.pi fun i => ?_
      by_cases h1 : i.val < n
      · simp only [valRow, dite_eq_left h1]
        exact CostAux.le (CostAux.map (CostAux.eval hd2 (a.symm ⟨i.val, h1⟩)) GatesAux.someOpt) (by omega)
      · simp only [valRow, dite_eq_right h1]
        exact CostAux.const D2 none
    exact CostAux.congr (CostAux.le hpi (by simp)) (fun _ => funext fun _ => (vp ..).symm)
  have cmp : Gates (fun p : Fin (2 ^ L) × Fin (2 ^ L) => p.1 ≤ p.2) (2 ^ shield 32 * (1 + L)) := by
    have h1 := GatesAux.fin_le (n := 2 ^ L)
    rw [Nat.clog_pow 2 _ (by decide)] at h1
    exact CostAux.le h1 (by rw [shield_eq]; omega)
  have hdel := deliver_cost (D := D2) cmp kc vc
  have hdel_le :
      256 * (0 + 0 + deliverPrice c r (2 ^ shield 32 * (1 + L) + width α + width (Fin (2 ^ L)))) ≤
      gatherPrice c (n + m) (width ι + width α) := by
    unfold deliverPrice gatherPrice
    rw [shield_eq, shield_eq, shield_eq, width_fin, Nat.clog_pow 2 _ (by decide), zero_add, zero_add]
    have hL : L = width ι + c.dH := by
      simp only [L, width_prod, width_fin, c.H_eq, Nat.clog_pow 2 _ (by decide)]
    have h2r : 2 ^ r ≤ 2 * (1 + (n + m)) := by
      cases hr : r with
      | zero => simp; omega
      | succ r' =>
        have hlt : 2 ^ r' < n + m := by
          have : r' < Nat.clog 2 (n + m) := by omega
          exact (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mp this
        rw [pow_succ, mul_two]; omega
    have hM_eq : 1 + r + c.dH = 1 + c.dH + r := by omega
    have hW : 1 + c.dH + r + (2 ^ 32 * (1 + L) + width α + L) ≤
        2 ^ 36 * (1 + c.dH + r + (width ι + width α)) := by rw [hL]; omega
    have hconst : 256 * 2 ^ 256 * 2 * 2 ^ 36 ≤ 2 ^ 400 := by
      have h1 : 256 * 2 ^ 256 * 2 * 2 ^ 36 = 2 ^ (8 + 256 + 1 + 36) := by
        rw [show (256 : ℕ) = 2 ^ 8 by decide, pow_add, pow_add, pow_add, pow_one]
      rw [h1]
      exact ScaleAux.two_pow_le_two_pow_iff (by decide)
    rw [hM_eq]
    calc 256 * (2 ^ 256 * 2 ^ r * (1 + c.dH + r) ^ 3 * (1 + c.dH + r + (2 ^ 32 * (1 + L) + width α + L)))
        ≤ 256 * (2 ^ 256 * (2 * (1 + (n + m))) * (1 + c.dH + r) ^ 3 *
            (2 ^ 36 * (1 + c.dH + r + (width ι + width α)))) := by gcongr
      _ = (256 * 2 ^ 256 * 2 * 2 ^ 36) * (1 + (n + m)) * (1 + c.dH + r) ^ 3 *
            (1 + c.dH + r + (width ι + width α)) := by ring
      _ ≤ 2 ^ 400 * (1 + (n + m)) * (1 + c.dH + r) ^ 3 * (1 + c.dH + r + (width ι + width α)) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hconst))
  refine MakesAux.restrict (CostAux.le hdel hdel_le) ?_
  rintro _ ⟨⟨i, p⟩, rfl⟩
  let q : Pos r := ⟨n + (b i).val, by omega⟩
  have qn : ¬ q.val < n := by simp [q]
  refine ⟨⟨q, some p⟩, ?_⟩
  funext s
  change Bus.send (deliver (key s.1) (val s.1) (pack c r (q, s.2))) (some p) =
    Bus.send (gather data s (req s) i) p
  suffices deliver (key s.1) (val s.1) (pack c r (q, s.2)) = some (gather data s (req s) i) by
    rw [this]; rfl
  let row := (req s i).1
  let j : Pos r := ⟨(a row).val, by omega⟩
  let l := (laneCode c).symm (req s i).2
  have kj : j.val < n := (a row).isLt
  have kq : key s.1 (pack c r (q, s.2)) = serial (req s i) := by
    rw [kp]; simp [keyRow, q]
  apply deliver_rule (j := pack c r (j, l))
  · exact (pack_lt (kj.trans_le (not_lt.mp qn) : j < q) ..).le
  · rw [kq, kp]; simp [keyRow, pid, j, l, row]
  · rw [vp]; simp [valRow, j, gather, l, row]
  intro k
  obtain ⟨⟨h, d⟩, rfl⟩ := (pack c r).surjective k
  rw [kq, kp, vp]
  by_cases t : h.val < n
  · simp only [keyRow, valRow, dite_eq_left t, pid]
    intro e _
    unfold gather
    rw [← serial_injective e]
    simp
  · simp [valRow, t]

end Diag
end Conjectures.Bsd.FlatsIndstepDiagCloseV1
