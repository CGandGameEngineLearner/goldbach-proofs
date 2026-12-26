import Mathlib
import Conjectures.Bsd.FlatsIndstepDiagCloseV1.M06SortPass

/-!
Stable sorting circuits (`reorder`, `sortIdx`, `sortRank`), `fill`, `deliver`, `serial`, `batch`.
Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0),
`OAI/NumberTheory/HeckeWeil/Flats/Sort/{Reorder,Batch}.lean`.
-/

noncomputable section

namespace Conjectures.Bsd.FlatsIndstepDiagCloseV1

open Conjectures.Bsd.ShaFlatsIndstepV1

variable {n : ℕ} {α β ι κ : Type}

def reorder [LinearOrder α] (keys : Fin n → α) (data : Fin n → β) :=
  data ∘ Tuple.sort keys

def sortIdx [LinearOrder α] (keys : Fin n → α) : Fin n → Fin n := Tuple.sort keys

def sortRank [LinearOrder α] (keys : Fin n → α) : Fin n → Fin n :=
  (Tuple.sort keys).symm

namespace Bitonic

open scoped Classical

variable {h : ℕ} {R : Type}

theorem card_pos : Nat.card (Pos h) = 2 ^ h := Nat.card_fin _

lemma pass_cost [Bus R] [Finite (Bus.Pin R)] (p : Pass h) {k : ℕ} {le : R → R → Prop}
    (cmp : Gates (fun q : R × R => le q.1 q.2) k) :
    Gates (p.step le) (2 ^ h * 1024 * (1 + k + width R)) := by
  unfold Pass.step
  let D0 := Deck.own (Pos h → R)
  have hpi : Cost D0 (fun x i =>
      let a := x i
      let b := x (p.peer i)
      if (if p.high i then le b a else le a b) then a else b)
      (∑ _i : Pos h, (k + 4 * width R)) := by
    refine CostAux.pi fun i => ?_
    have ha : Cost D0 (fun x => x i) 0 := CostAux.eval (CostAux.own _) i
    have hb : Cost D0 (fun x => x (p.peer i)) 0 := CostAux.eval (CostAux.own _) (p.peer i)
    have hc : Cost D0 (fun x => if p.high i then le (x (p.peer i)) (x i) else le (x i) (x (p.peer i))) k := by
      cases hh : p.high i
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have h1 := CostAux.map (CostAux.pair ha hb) cmp
        exact CostAux.le h1 (by omega)
      · simp only [↓reduceIte]
        have h1 := CostAux.map (CostAux.pair hb ha) cmp
        exact CostAux.le h1 (by omega)
    have hite := CostAux.itePin hc ha hb
    exact CostAux.le hite (by omega)
  refine CostAux.le hpi ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have h1 : k + 4 * width R ≤ 1024 * (1 + k + width R) := by omega
  calc 2 ^ h * (k + 4 * width R) ≤ 2 ^ h * (1024 * (1 + k + width R)) :=
        Nat.mul_le_mul_left _ h1
    _ = 2 ^ h * 1024 * (1 + k + width R) := by ring

lemma act_cost [Bus R] [Finite (Bus.Pin R)] (ps : List (Pass h)) {k : ℕ} {le : R → R → Prop}
    (cmp : Gates (fun q : R × R => le q.1 q.2) k) :
    Gates (act ps le) (ps.length * (2 ^ h * 1024 * (1 + k + width R))) := by
  induction ps with
  | nil =>
    change Gates (fun x : Pos h → R => x) _
    exact CostAux.le (CostAux.own _) (Nat.zero_le _)
  | cons p ps ih =>
    change Gates (fun x => act ps le (p.step le x)) _
    have h1 := CostAux.map (pass_cost p cmp) ih
    rw [List.length_cons, add_mul, one_mul]
    exact CostAux.le h1 (by omega)

theorem seq_sorted {γ : Type*} [LinearOrder γ] {m : ℕ} (lt : n ≤ m)
    (x : Fin m → R) (σ : Equiv.Perm (Fin m)) (key : R → γ)
    (mono : Monotone (key ∘ x ∘ σ))
    (sep : ∀ i j : Fin m, i.val < n → n ≤ j.val → key (x i) < key (x j)) :
    ∃ τ : Equiv.Perm (Fin n), ∀ i, σ (Fin.castLE lt i) = Fin.castLE lt (τ i) := by
  have ok (i : Fin n) : (σ (Fin.castLE lt i)).val < n := by
    by_contra! hn
    let a (j : Fin n) := σ.symm (Fin.castLE lt j)
    have h (j) : (a j).val < i.val := by
      by_contra! h
      have e := mono (show Fin.castLE lt i ≤ a j from h)
      exact (sep _ _ j.isLt hn).not_ge (by simpa [a] using e)
    have hinj : Function.Injective (fun j => (⟨(a j).val, h j⟩ : Fin i.val)) := by
      intro j k e
      have e' := congrArg Fin.val e
      exact Fin.castLE_injective lt (σ.symm.injective (Fin.ext e'))
    have := Fintype.card_le_of_injective _ hinj
    simp [Nat.not_le.mpr i.isLt] at this
  let f i := (⟨_, ok i⟩ : Fin n)
  have hinj : Function.Injective f := by
    intro j k e
    have e' := congrArg Fin.val e
    exact Fin.castLE_injective lt (σ.injective (Fin.ext e'))
  exact ⟨Equiv.ofBijective f ((Finite.injective_iff_bijective).mp hinj), fun _ => rfl⟩

abbrev Item (n : ℕ) (α β : Type) := Bool × α × Fin n × β

variable [LinearOrder α]

def key (x : Item n α β) : Bool ×ₗ (α ×ₗ Fin n) :=
  toLex (x.1, toLex (x.2.1, x.2.2.1))

def packet (i : Fin n) (a : Fin n → α) (b : Fin n → β) (j : Pos h) : Item n α β :=
  if hj : j.val < n then
    let k := (⟨j.val, hj⟩ : Fin n)
    (false, a k, k, b k)
  else (true, a i, i, b i)

def route (i : Fin n) (a : Fin n → α) (b : Fin n → β) : Pos h → Item n α β :=
  act (network h) (fun x y => key x ≤ key y) (packet i a b)

theorem route_data (hle : n ≤ 2 ^ h) (i : Fin n) (a : Fin n → α) (b : Fin n → β) (j : Fin n) :
    (route i a b (Fin.castLE hle j)).2.2.2 = reorder a b j := by
  let x : Pos h → Item n α β := packet i a b
  obtain ⟨σ, e⟩ : ∃ σ : Equiv.Perm (Pos h), route i a b = x ∘ σ := perm ..
  have mono : Monotone (key ∘ x ∘ σ) := by rw [← e]; exact sorted key x
  obtain ⟨τ, d⟩ := seq_sorted hle x σ key mono (by
    intro j k hj hk
    unfold key
    apply Prod.Lex.toLex_lt_toLex.mpr
    left
    simp [x, packet, hj, hk.not_gt])
  have early (k : Fin n) : x (σ (Fin.castLE hle k)) =
      (false, a (τ k), τ k, b (τ k)) := by
    rw [d]
    simp [x, packet]
  have rel (k l : Fin n) (le : k ≤ l) : a (τ k) < a (τ l) ∨ a (τ k) = a (τ l) ∧ τ k ≤ τ l := by
    have := mono (show Fin.castLE hle k ≤ Fin.castLE hle l from le)
    simpa [early, key, Prod.Lex.toLex_le_toLex] using this
  have : τ = Tuple.sort a := Tuple.eq_sort_iff.mpr
    ⟨fun k l le => (rel k l le).elim le_of_lt (fun p => p.1.le),
     fun k l hle' eq => ((rel k l hle').resolve_left (not_lt.mpr eq.ge)).2⟩
  rw [e, Function.comp_apply, early, this]
  rfl

theorem ble : Gates (fun p : Bool × Bool => p.1 < p.2) 32 := by
  let D0 := Deck.own (Bool × Bool)
  have h1 : Cost D0 (fun p : Bool × Bool => (!p.1) = true) 1 :=
    CostAux.map (CostAux.map (CostAux.fst (CostAux.own (Bool × Bool))) GatesAux.notBool)
      GatesAux.true_eq
  have h2 : Cost D0 (fun p : Bool × Bool => p.2 = true) 0 :=
    CostAux.map (CostAux.snd (CostAux.own (Bool × Bool))) GatesAux.true_eq
  have h3 := CostAux.map (CostAux.pair h1 h2) GatesAux.andProp
  exact CostAux.congr (CostAux.le h3 (by omega)) (by rintro ⟨_ | _, _ | _⟩ <;> simp)

variable [Bus α] [Bus β] [Finite (Bus.Pin α)]

theorem key_cmp {k : ℕ} (cmp : Gates (fun p : α × α => p.1 ≤ p.2) k) :
    Gates (fun p : Item n α β × Item n α β => key p.1 ≤ key p.2)
      (2 ^ 24 * (1 + k + width α + Nat.clog 2 n)) := by
  let S := Item n α β × Item n α β
  let D0 := Deck.own S
  have lt_gate : Gates (fun p : α × α => p.1 < p.2) (k + 1) := by
    have hswap : Cost (.own (α × α)) (fun p : α × α => (p.2, p.1)) 0 :=
      CostAux.pair (CostAux.snd (CostAux.own _)) (CostAux.fst (CostAux.own _))
    have h1 := CostAux.map (CostAux.map hswap cmp) GatesAux.notProp
    exact CostAux.congr (CostAux.le h1 (by omega)) (fun p => by simp)
  have hb1 : Cost D0 (fun p : S => p.1.1) 0 := CostAux.fst (CostAux.fst (CostAux.own S))
  have hb2 : Cost D0 (fun p : S => p.2.1) 0 := CostAux.fst (CostAux.snd (CostAux.own S))
  have ha1 : Cost D0 (fun p : S => p.1.2.1) 0 := CostAux.fst (CostAux.snd (CostAux.fst (CostAux.own S)))
  have ha2 : Cost D0 (fun p : S => p.2.2.1) 0 := CostAux.fst (CostAux.snd (CostAux.snd (CostAux.own S)))
  have hi1 : Cost D0 (fun p : S => p.1.2.2.1) 0 :=
    CostAux.fst (CostAux.snd (CostAux.snd (CostAux.fst (CostAux.own S))))
  have hi2 : Cost D0 (fun p : S => p.2.2.2.1) 0 :=
    CostAux.fst (CostAux.snd (CostAux.snd (CostAux.snd (CostAux.own S))))
  have hblt : Cost D0 (fun p : S => p.1.1 < p.2.1) 32 :=
    CostAux.le (CostAux.map (CostAux.pair hb1 hb2) ble) (by omega)
  have hbeq : Cost D0 (fun p : S => p.1.1 = p.2.1) 2 := by
    have h := CostAux.map (CostAux.pair hb1 hb2) GatesAux.eq_pin
    rw [width_bool] at h; exact CostAux.le h (by omega)
  have halt : Cost D0 (fun p : S => p.1.2.1 < p.2.2.1) (k + 1) :=
    CostAux.le (CostAux.map (CostAux.pair ha1 ha2) lt_gate) (by omega)
  have haeq : Cost D0 (fun p : S => p.1.2.1 = p.2.2.1) (2 * width α) :=
    CostAux.le (CostAux.map (CostAux.pair ha1 ha2) GatesAux.eq_pin) (by omega)
  have hile : Cost D0 (fun p : S => p.1.2.2.1 ≤ p.2.2.2.1) (128 * (1 + Nat.clog 2 n)) :=
    CostAux.le (CostAux.map (CostAux.pair hi1 hi2) GatesAux.fin_le) (by omega)
  have hr2 := CostAux.map (CostAux.pair haeq hile) GatesAux.andProp
  have hr1 := CostAux.map (CostAux.pair halt hr2) GatesAux.orProp
  have hr0 := CostAux.map (CostAux.pair hbeq hr1) GatesAux.andProp
  have hall := CostAux.map (CostAux.pair hblt hr0) GatesAux.orProp
  have hbound :
      32 + (2 + ((k + 1) + (2 * width α + 128 * (1 + Nat.clog 2 n) + 1) + 1) + 1) + 1 ≤
      2 ^ 24 * (1 + k + width α + Nat.clog 2 n) := by omega
  exact CostAux.congr (CostAux.le hall hbound)
    (fun p => by simp only [key, Prod.Lex.toLex_le_toLex])

end Bitonic

open Bitonic

section Reorder
variable [LinearOrder α] [Bus α] [Bus β] [Finite (Bus.Pin α)] [Finite (Bus.Pin β)]

def sortCost (n w : ℕ) :=
  2 ^ (shield 64) * (1 + n) * (1 + Nat.clog 2 n) ^ 2 * (1 + Nat.clog 2 n + w)

theorem GatesAux.reorder_wire {k : ℕ}
    (cmp : Gates (fun p : α × α => p.1 ≤ p.2) k) :
    Gates (fun p : (Fin n → α) × (Fin n → β) => reorder p.1 p.2)
      (sortCost n (k + width α + width β)) := by
  cases isEmpty_or_nonempty (Fin n)
  · exact CostAux.congr (CostAux.le (CostAux.snd (CostAux.own _)) (Nat.zero_le _))
      (fun _ => Subsingleton.elim ..)
  let i0 := Classical.ofNonempty (α := Fin n)
  let h := Nat.clog 2 n
  have lt : n ≤ 2 ^ h := Nat.le_pow_clog (by decide : 1 < 2) n
  let S := (Fin n → α) × (Fin n → β)
  let D0 := Deck.own S
  have hpkt : Cost D0 (fun p : S => packet (h := h) i0 p.1 p.2) 0 := by
    have hpi : Cost D0 (fun p : S => packet (h := h) i0 p.1 p.2) (∑ _j : Pos h, 0) := by
      refine CostAux.pi fun j => ?_
      unfold packet
      by_cases hj : j.val < n
      · simp only [hj, ↓reduceDIte]
        let kk : Fin n := ⟨j.val, hj⟩
        have ha : Cost D0 (fun p : S => p.1 kk) 0 := CostAux.eval (CostAux.fst (CostAux.own S)) kk
        have hb : Cost D0 (fun p : S => p.2 kk) 0 := CostAux.eval (CostAux.snd (CostAux.own S)) kk
        exact CostAux.pair (CostAux.const D0 false)
          (CostAux.pair ha (CostAux.pair (CostAux.const D0 kk) hb))
      · simp only [hj, ↓reduceDIte]
        have ha : Cost D0 (fun p : S => p.1 i0) 0 := CostAux.eval (CostAux.fst (CostAux.own S)) i0
        have hb : Cost D0 (fun p : S => p.2 i0) 0 := CostAux.eval (CostAux.snd (CostAux.own S)) i0
        exact CostAux.pair (CostAux.const D0 true)
          (CostAux.pair ha (CostAux.pair (CostAux.const D0 i0) hb))
    simpa using hpi
  have hact := CostAux.map hpkt
    (act_cost (R := Item n α β) (le := fun x y => key x ≤ key y) (network h)
      (key_cmp (β := β) (n := n) cmp))
  have hout_inner : Cost (deckAdd D0 (fun p : S => route (h := h) i0 p.1 p.2))
      (fun p : S => fun j : Fin n => (route (h := h) i0 p.1 p.2 (Fin.castLE lt j)).2.2.2) 0 := by
    have hlast := CostAux.last D0 (fun p : S => route (h := h) i0 p.1 p.2)
    have hpi : Cost (deckAdd D0 (fun p : S => route (h := h) i0 p.1 p.2))
        (fun p j => (route (h := h) i0 p.1 p.2 (Fin.castLE lt j)).2.2.2) (∑ _j : Fin n, 0) :=
      CostAux.pi fun j => CostAux.snd (CostAux.snd (CostAux.snd (CostAux.eval hlast (Fin.castLE lt j))))
    simpa using hpi
  have hout := CostAux.bind hact hout_inner
  have h2h : 2 ^ h ≤ 2 * n := by
    have hn : 0 < n := Fin.pos i0
    rcases eq_or_lt_of_le (Nat.one_le_iff_ne_zero.mpr hn.ne') with rfl | hn1
    · simp [h]
    · have hpos : 0 < h := Nat.clog_pos (by decide) hn1
      have hpred : 2 ^ (h - 1) < n := by
        by_contra! hge
        have hle' : Nat.clog 2 n ≤ h - 1 := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hge
        omega
      have : 2 ^ h = 2 * 2 ^ (h - 1) := by
        conv_lhs => rw [show h = (h - 1) + 1 by omega, pow_succ, mul_comm]
      omega
  have hwid : width (Item n α β) = 1 + width α + Nat.clog 2 n + width β := by
    simp only [Item, width_prod, width_bool, width_fin]; omega
  have hlen : (network h).length ≤ h ^ 2 := length_network
  have hbound :
      (0 + (network h).length * (2 ^ h * 1024 * (1 + 2 ^ 24 * (1 + k + width α + Nat.clog 2 n) + width (Item n α β)))) + 0 ≤
      sortCost n (k + width α + width β) := by
    unfold sortCost
    rw [add_zero, zero_add, shield_eq, hwid]
    have hA : 1 + 2 ^ 24 * (1 + k + width α + h) + (1 + width α + h + width β) ≤
        2 ^ 26 * (1 + h + (k + width α + width β)) := by omega
    have hB : 2 ^ h ≤ 2 * (1 + n) := by omega
    have hC : (network h).length ≤ (1 + h) ^ 2 := hlen.trans (Nat.pow_le_pow_left (by omega) 2)
    calc (network h).length * (2 ^ h * 1024 * (1 + 2 ^ 24 * (1 + k + width α + h) + (1 + width α + h + width β)))
        ≤ (1 + h) ^ 2 * ((2 * (1 + n)) * 1024 * (2 ^ 26 * (1 + h + (k + width α + width β)))) := by
          gcongr
      _ = (2 * 1024 * 2 ^ 26) * (1 + n) * (1 + h) ^ 2 * (1 + h + (k + width α + width β)) := by ring
      _ ≤ 2 ^ 64 * (1 + n) * (1 + h) ^ 2 * (1 + h + (k + width α + width β)) := by
          gcongr; norm_num
  exact CostAux.congr (CostAux.le hout hbound) (fun _ => funext (route_data lt i0 _ _))

theorem GatesAux.sortIdx_wire {k : ℕ}
    (cmp : Gates (fun p : α × α => p.1 ≤ p.2) k) :
    Gates (@sortIdx n α _) (sortCost n (k + width α + width (Fin n))) := by
  change Gates (fun x : Fin n → α => reorder x id) _
  have h1 := CostAux.map (CostAux.pair (CostAux.own (Fin n → α)) (CostAux.const (.own (Fin n → α)) (@id (Fin n))))
    (GatesAux.reorder_wire (β := Fin n) cmp)
  exact CostAux.le h1 (by omega)

end Reorder

theorem sortRank_eq [LinearOrder α] (keys : Fin n → α) : sortRank keys = sortIdx (sortIdx keys) := by
  unfold sortRank sortIdx
  rw [Tuple.sort_perm]
  rfl

theorem GatesAux.sortRank_wire [LinearOrder α] [Bus α] [Finite (Bus.Pin α)] {k : ℕ}
    (cmp : Gates (fun p : α × α => p.1 ≤ p.2) k) :
    Gates (@sortRank n α _) (2 ^ (shield 32) * sortCost n (k + width α)) := by
  rw [funext sortRank_eq]
  have h1 := CostAux.map (GatesAux.sortIdx_wire cmp) (GatesAux.sortIdx_wire (n := n) GatesAux.fin_le)
  refine CostAux.le h1 ?_
  unfold sortCost
  rw [shield_eq, shield_eq, width_fin]
  have hA : 1 + Nat.clog 2 n + (k + width α + Nat.clog 2 n) ≤ 2 * (1 + Nat.clog 2 n + (k + width α)) := by omega
  have hB : 1 + Nat.clog 2 n + (128 * (1 + Nat.clog 2 n) + Nat.clog 2 n + Nat.clog 2 n) ≤
      256 * (1 + Nat.clog 2 n + (k + width α)) := by omega
  set B := 2 ^ 64 * (1 + n) * (1 + Nat.clog 2 n) ^ 2
  set C := 1 + Nat.clog 2 n + (k + width α)
  calc B * (1 + Nat.clog 2 n + (k + width α + Nat.clog 2 n)) +
        B * (1 + Nat.clog 2 n + (128 * (1 + Nat.clog 2 n) + Nat.clog 2 n + Nat.clog 2 n))
      ≤ B * (2 * C) + B * (256 * C) := by gcongr
    _ = 258 * (B * C) := by ring
    _ ≤ 2 ^ 32 * (B * C) := by gcongr; norm_num

def fill (x : Fin n → Option α) : Fin n → Option α :=
  let scan := run n none (fun i p => if (x i).isSome then x i else p)
  fun i => scan i.succ

theorem fill_rule {x : Fin n → Option α} {a : α} {j i : Fin n}
    (le : j ≤ i) (anchor : x j = some a)
    (ok : ∀ k, j ≤ k → k ≤ i → (x k).isSome → x k = some a) :
    fill x i = some a := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    simp only [fill, run_succ]
    split
    · exact ok i le le_rfl ‹_›
    · rename_i hn
      have lt : j < i := le.lt_of_ne (by rintro rfl; simp [anchor] at hn)
      let p : Fin n := ⟨i.val - 1, by omega⟩
      have e : p.succ = i.castSucc := by ext; dsimp [p]; omega
      rw [← e]
      have pl : p < i := Fin.lt_def.mpr (by dsimp [p]; omega)
      exact ih p pl (Fin.le_def.mpr (by dsimp [p]; omega))
        (fun k jk kp => ok k jk (kp.trans pl.le))

theorem GatesAux.fill_wire [Bus α] [Finite (Bus.Pin α)] :
    Gates (fill (α := α) (n := n)) (65536 * (1 + width α) * n) := by
  unfold fill
  let D0 := Deck.own (Fin n → Option α)
  let rf : (Fin n → Option α) → Fin (n + 1) → Option α :=
    fun x => run n (none : Option α) (fun i p => if (x i).isSome then x i else p)
  have hrun : Cost D0 rf (0 + ∑ _i : Fin n, (4 * width (Option α))) := by
    refine CostAux.run_wire (fun _ => none) (fun x i p => if (x i).isSome then x i else p)
      (CostAux.const D0 none) (fun i => ?_)
    let prev : (Fin n → Option α) → Option α := fun x => rf x i.castSucc
    let D1 := deckAdd D0 prev
    have hxi : Cost D1 (fun x : Fin n → Option α => x i) 0 :=
      CostAux.eval (CostAux.weaken (CostAux.own (Fin n → Option α)) prev) i
    have hcond : Cost D1 (fun x : Fin n → Option α => (x i).isSome = true) 0 :=
      CostAux.map (CostAux.map hxi GatesAux.isSome) GatesAux.true_eq
    have hprev : Cost D1 prev 0 := CostAux.last D0 prev
    exact CostAux.le (CostAux.itePin hcond hxi hprev) (by omega)
  have hout_inner : Cost (deckAdd D0 rf) (fun (x : Fin n → Option α) (i : Fin n) => rf x i.succ) 0 := by
    have hlast := CostAux.last D0 rf
    have hpi : Cost (deckAdd D0 rf) (fun (x : Fin n → Option α) (i : Fin n) => rf x i.succ)
        (∑ _i : Fin n, 0) :=
      CostAux.pi fun i => CostAux.eval hlast i.succ
    simpa using hpi
  have hout := CostAux.bind hrun hout_inner
  refine CostAux.le hout ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, width_option,
    zero_add, add_zero]
  have : 4 * (width α + 1) ≤ 65536 * (1 + width α) := by omega
  calc n * (4 * (width α + 1)) ≤ n * (65536 * (1 + width α)) := Nat.mul_le_mul_left n this
    _ = 65536 * (1 + width α) * n := by ring

def deliver [LinearOrder α] (keys : Fin n → α) (data : Fin n → Option β) :=
  let filled := fill (reorder keys data)
  reorder (sortIdx keys) filled

theorem deliver_rule [LinearOrder α] {keys : Fin n → α} {x : Fin n → Option β}
    {a : β} {i j : Fin n}
    (le : j ≤ i) (same : keys j = keys i) (anchor : x j = some a)
    (ok : ∀ k, keys k = keys i → (x k).isSome → x k = some a) :
    deliver keys x i = some a := by
  let σ := Tuple.sort keys
  have mono : Monotone (keys ∘ σ) := Tuple.monotone_sort keys
  have early : σ.symm j ≤ σ.symm i := by
    by_contra! late
    have tie := (Tuple.eq_sort_iff.mp (show σ = Tuple.sort keys from rfl)).2 late.le
      (by simpa using same.symm)
    simp only [Equiv.apply_symm_apply] at tie
    have hne : i ≠ j := fun h => late.ne (congrArg σ.symm h)
    exact (lt_of_le_of_ne tie hne).not_ge le
  unfold deliver reorder sortIdx
  rw [Tuple.sort_perm]
  apply fill_rule early
  · change x (σ (σ.symm j)) = _
    simpa
  · intro k lk rk
    have lo := mono lk
    have hi := mono rk
    simp only [Function.comp_apply, Equiv.apply_symm_apply, same] at lo hi
    exact ok _ (le_antisymm hi lo)

theorem GatesAux.deliver_wire [LinearOrder α]
    [Bus α] [Finite (Bus.Pin α)] [Bus β] [Finite (Bus.Pin β)] {k : ℕ}
    (cmp : Gates (fun p : α × α => p.1 ≤ p.2) k) :
    Gates (fun p : (Fin n → α) × (Fin n → Option β) => deliver p.1 p.2)
      (2 ^ (shield 32) * sortCost n (k + width α + width β)) := by
  unfold deliver
  let S := (Fin n → α) × (Fin n → Option β)
  let D0 := Deck.own S
  have hreord := CostAux.map (CostAux.own S) (GatesAux.reorder_wire (β := Option β) cmp)
  have hfill := CostAux.map hreord (GatesAux.fill_wire (α := β) (n := n))
  have hsidx := CostAux.map (CostAux.fst (CostAux.own S)) (GatesAux.sortIdx_wire cmp)
  have hout := CostAux.map (CostAux.pair hsidx hfill)
    (GatesAux.reorder_wire (α := Fin n) (β := Option β) GatesAux.fin_le)
  refine CostAux.le hout ?_
  unfold sortCost
  rw [shield_eq, shield_eq, width_option, width_fin]
  set h := Nat.clog 2 n
  set B := 2 ^ 64 * (1 + n) * (1 + h) ^ 2
  set C := 1 + h + (k + width α + width β)
  have h1 : 1 + h + (k + width α + (width β + 1)) ≤ 2 * C := by omega
  have h2 : 1 + h + (k + width α + h) ≤ 2 * C := by omega
  have h3 : 1 + h + (128 * (1 + h) + h + (width β + 1)) ≤ 256 * C := by omega
  have h4 : 65536 * (1 + width β) * n ≤ B * C := by
    have hB : 65536 * n ≤ B := by
      have : 1 ≤ (1 + h) ^ 2 := by nlinarith
      calc 65536 * n ≤ 2 ^ 64 * (1 + n) := by omega
        _ = 2 ^ 64 * (1 + n) * 1 := (mul_one _).symm
        _ ≤ B := Nat.mul_le_mul_left _ this
    have hC : 1 + width β ≤ C := by omega
    calc 65536 * (1 + width β) * n = (65536 * n) * (1 + width β) := by ring
      _ ≤ B * C := Nat.mul_le_mul hB hC
  have hsum :
      (0 + B * (1 + h + (k + width α + h))) +
      (0 + B * (1 + h + (k + width α + (width β + 1))) + 65536 * (1 + width β) * n) +
      B * (1 + h + (128 * (1 + h) + h + (width β + 1))) ≤
      261 * (B * C) := by
    have ha : B * (1 + h + (k + width α + h)) ≤ B * (2 * C) := Nat.mul_le_mul_left B h2
    have hb : B * (1 + h + (k + width α + (width β + 1))) ≤ B * (2 * C) := Nat.mul_le_mul_left B h1
    have hc : B * (1 + h + (128 * (1 + h) + h + (width β + 1))) ≤ B * (256 * C) :=
      Nat.mul_le_mul_left B h3
    linarith
  calc _ ≤ 261 * (B * C) := hsum
    _ ≤ 2 ^ 32 * (B * C) := by gcongr; norm_num

section Serial
variable [Bus α] [Finite (Bus.Pin α)]

def serial (a : α) : Fin (2 ^ width α) :=
  let u : Bits (width α) := Bus.send a ∘ (Finite.equivFin (Bus.Pin α)).symm
  ⟨ofBits u, ofBits_lt u⟩

theorem serial_injective : Function.Injective (serial (α := α)) := by
  intro a b e
  have h := congrArg (fun v => bits (width α) v.val) e
  simp only [serial, bits_ofBits] at h
  exact Bus.inj ((Finite.equivFin _).symm.surjective.injective_comp_right h)

theorem GatesAux.serial_wire : Gates (serial (α := α)) 0 := by
  unfold serial
  refine CostAux.fin (fun a => ofBits_lt _) ?_
  have hu : Cost (.own α) (fun a i => Bus.send a ((Finite.equivFin (Bus.Pin α)).symm i)) 0 := by
    have hpi : Cost (.own α) (fun a i => Bus.send a ((Finite.equivFin (Bus.Pin α)).symm i))
        (∑ _i : Fin (width α), 0) :=
      CostAux.pi fun i => CostAux.eval (CostAux.send_wire (CostAux.own α)) _
    simpa using hpi
  exact CostAux.map hu GatesAux.fromBits

end Serial

theorem GatesAux.append_fin [Bus α] {m : ℕ} :
    Gates (fun p : (Fin m → α) × (Fin n → α) => Fin.append p.1 p.2) 0 := by
  apply Makes.free
  rintro _ ⟨⟨i, b⟩, rfl⟩
  induction i using Fin.addCases with
  | left i =>
    refine .inl ⟨Sum.inl ⟨i, b⟩, ?_⟩
    change (fun p => Bus.send (p.1 i) b) =
      fun p : (Fin m → α) × (Fin n → α) => Bus.send (Fin.append p.1 p.2 _) b
    simp
  | right i =>
    refine .inl ⟨Sum.inr ⟨i, b⟩, ?_⟩
    change (fun p => Bus.send (p.2 i) b) =
      fun p : (Fin m → α) × (Fin n → α) => Bus.send (Fin.append p.1 p.2 _) b
    simp

theorem deliver_batch [LinearOrder α] {m : ℕ} (mem : Fin m → ι)
    (covers : Function.Surjective mem)
    (key : ι → α) (inj : Function.Injective key)
    (data : ι → β) (query : Fin n → ι) (i : Fin n) :
    deliver (Fin.append (fun j => key (mem j)) (fun j => key (query j)))
      (Fin.append (fun j => some (data (mem j))) (fun _ => none))
      (i.natAdd m) = some (data (query i)) := by
  obtain ⟨j, h⟩ := covers (query i)
  apply deliver_rule (j := j.castAdd n)
  · rw [Fin.le_def]; simp; omega
  · simp [h]
  · simp [h]
  · intro k
    induction k using Fin.addCases with
    | left l =>
      intro e
      have : mem l = query i := inj (by simpa using e)
      simp [this]
    | right l => simp

def batch (data : ι → α) (addr : κ → ι) : κ → α := data ∘ addr

section BatchWire
variable [Bus ι] [Finite (Bus.Pin ι)] [Finite ι] [Finite κ] [Bus α] [Finite (Bus.Pin α)]

theorem GatesAux.batch_wire :
    Gates (fun p : (ι → α) × (κ → ι) => batch p.1 p.2)
      (2 ^ (shield 80) * sortCost (Nat.card ι + Nat.card κ) (width ι + width α)) := by
  suffices Gates (fun p : (ι → α) × (κ → ι) => fun i => some (p.1 (p.2 i)))
      (2 ^ (shield 80) * sortCost (Nat.card ι + Nat.card κ) (width ι + width α)) by
    apply MakesAux.restrict this
    rintro _ ⟨⟨i, j⟩, rfl⟩
    exact ⟨⟨i, some j⟩, rfl⟩
  let a := (Finite.equivFin ι).symm
  let b := (Finite.equivFin κ).symm
  let S := (ι → α) × (κ → ι)
  let D0 := Deck.own S
  let m := Nat.card ι
  let r := Nat.card κ
  have hkeys1 : Cost D0 (fun _ : S => fun j : Fin m => serial (a j)) 0 := CostAux.const D0 _
  have hkeys2 : Cost D0 (fun p : S => fun j : Fin r => serial (p.2 (b j))) 0 := by
    have hpi : Cost D0 (fun p : S => fun j : Fin r => serial (p.2 (b j))) (∑ _j : Fin r, 0) :=
      CostAux.pi fun j =>
        CostAux.map (CostAux.eval (CostAux.snd (CostAux.own S)) (b j)) GatesAux.serial_wire
    simpa using hpi
  have hkeys : Cost D0
      (fun p : S => Fin.append (fun j => serial (a j)) (fun j => serial (p.2 (b j)))) 0 :=
    CostAux.map (CostAux.pair hkeys1 hkeys2) GatesAux.append_fin
  have hdata1 : Cost D0 (fun p : S => fun j : Fin m => some (p.1 (a j))) 0 := by
    have hpi : Cost D0 (fun p : S => fun j : Fin m => some (p.1 (a j))) (∑ _j : Fin m, 0) :=
      CostAux.pi fun j =>
        CostAux.map (CostAux.eval (CostAux.fst (CostAux.own S)) (a j)) GatesAux.someOpt
    simpa using hpi
  have hdata2 : Cost D0 (fun _ : S => fun _ : Fin r => (none : Option α)) 0 := CostAux.const D0 _
  have hdata : Cost D0
      (fun p : S => Fin.append (fun j => some (p.1 (a j))) (fun _ : Fin r => (none : Option α))) 0 :=
    CostAux.map (CostAux.pair hdata1 hdata2) GatesAux.append_fin
  let delF : S → Fin (m + r) → Option α := fun p =>
    deliver (Fin.append (fun j => serial (a j)) (fun j => serial (p.2 (b j))))
      (Fin.append (fun j => some (p.1 (a j))) (fun _ : Fin r => (none : Option α)))
  have hdel : Cost D0 delF
      (0 + 0 + 2 ^ shield 32 *
        sortCost (m + r) (128 * (1 + Nat.clog 2 (2 ^ width ι)) + width (Fin (2 ^ width ι)) + width α)) :=
    CostAux.map (CostAux.pair hkeys hdata)
      (GatesAux.deliver_wire (α := Fin (2 ^ width ι)) (β := α) (n := m + r) GatesAux.fin_le)
  have hout_inner : Cost (deckAdd D0 delF)
      (fun (p : S) (i : κ) => delF p ((b.symm i).natAdd m)) 0 := by
    have hlast := CostAux.last D0 delF
    have hpi : Cost (deckAdd D0 delF)
        (fun (p : S) (i : κ) => delF p ((b.symm i).natAdd m)) (tally (fun _ : κ => 0)) :=
      CostAux.pi' (D := deckAdd D0 delF)
        (fun (p : S) (i : κ) => delF p ((b.symm i).natAdd m)) (fun _ => 0)
        (fun i => CostAux.eval hlast ((b.symm i).natAdd m))
    rwa [tally_zero] at hpi
  have hout := CostAux.bind hdel hout_inner
  have hbound :
      (0 + 0 + 2 ^ shield 32 *
        sortCost (m + r) (128 * (1 + Nat.clog 2 (2 ^ width ι)) + width (Fin (2 ^ width ι)) + width α)) + 0 ≤
      2 ^ shield 80 * sortCost (m + r) (width ι + width α) := by
    unfold sortCost
    rw [shield_eq, shield_eq, shield_eq, width_fin, Nat.clog_pow 2 (width ι) (by decide)]
    set B := 2 ^ 64 * (1 + (m + r)) * (1 + Nat.clog 2 (m + r)) ^ 2
    set C := 1 + Nat.clog 2 (m + r) + (width ι + width α)
    have hC : 1 + Nat.clog 2 (m + r) + (128 * (1 + width ι) + width ι + width α) ≤ 256 * C := by
      omega
    calc 0 + 0 + 2 ^ 32 * (B * (1 + Nat.clog 2 (m + r) + (128 * (1 + width ι) + width ι + width α))) + 0
        = 2 ^ 32 * (B * (1 + Nat.clog 2 (m + r) + (128 * (1 + width ι) + width ι + width α))) := by omega
      _ ≤ 2 ^ 32 * (B * (256 * C)) := by gcongr
      _ = (2 ^ 32 * 256) * (B * C) := by ring
      _ ≤ 2 ^ 80 * (B * C) := by gcongr; norm_num
  refine CostAux.congr (CostAux.le hout hbound) (fun p => funext fun i => ?_)
  simpa using deliver_batch a a.surjective serial serial_injective p.1
    (fun j => p.2 (b j)) (b.symm i)

end BatchWire

end Conjectures.Bsd.FlatsIndstepDiagCloseV1
