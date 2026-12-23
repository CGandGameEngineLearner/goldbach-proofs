import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book070
import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book071
-- SPDX-License-Identifier: Apache-2.0
-- Adapted from OpenAI, openai/math, 25d68c071b4859f800ddbe07a3d51f37830104d2.
-- Modules combined and proof scripts updated for version 4.36.0 and Mathlib.
section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Processor.PacketKernel

open Diagonal Classical Finset
variable {F : Type} [Field F] {n h p w t r N d : ℕ} (A : Expansion F n h)
  {hn : 2 ≤ n} {R : A.Report r d} {c : Class r}

def agrees (e : MemberOrder A hn R c p) (mode : Mode) (x : Inputs A p w t → Bool)
    (z : A.Alphabet hn N R c) : Prop :=
  symbol A e z = raw A x ∧ (mode.share = true →
    ∀ j, A.alphabetCode hn N R c z j = compact A x (Fin.ofNat (2 ^ t) j.val))

def product (e : MemberOrder A hn R c p) (mode : Mode) (x : Inputs A p w t → Bool)
    (z : A.Alphabet hn N R c) : F :=
  ∏ j, modeValue A mode (z.1.val (e j)) R.1 (fun s => row A x j (.inl (false, s)))
    (fun s => row A x j (.inl (true, s))) (A.shared N R c) (z.2 (e j))

private theorem check_iff (e : MemberOrder A hn R c p) (mode : Mode) (x : Inputs A p w t → Bool)
    (z : A.Alphabet hn N R c) (hz : symbol A e z = raw A x)
    (hcut : mode.cut = A.shared N R c) (hcap : p * (prefixSize A + reserve A) ≤ 2 ^ t) :
    (mode.share = true → PackCode.Matches t (valueAt A x) (markAt A R.1 mode x) (compact A x)) ↔
      agrees A e mode x z := by
  simp only [agrees, hz, true_and]
  by_cases hm : mode.share = true
  · have hh : A.shared N R c = true := by rw [← hcut]; cases mode <;> simp_all [Mode.share, Mode.cut]
    have h := (symbol_width A e z).trans hcap
    have he (j : Fin (A.classWidth R c)) : Fin.ofNat (2 ^ t) j.val = Fin.castLE h j :=
      Fin.ext (Nat.mod_eq_of_lt (j.isLt.trans_le h))
    simp only [hm, true_implies, match_code A e z mode x hz hcut hh hcap, funext_iff,
      Function.comp_apply, he]
  · simp [hm]

theorem kernel_eq (e : MemberOrder A hn R c p) (mode : Mode) (x : Inputs A p w t → Bool)
    (hcut : mode.cut = A.shared N R c) (hcap : p * (prefixSize A + reserve A) ≤ 2 ^ t)
    (he : ∀ s, expected A x s = (R.2 (c, s)).val) :
    kernel A R.1 mode x = ∑ z : A.Alphabet hn N R c, if agrees A e mode x z then product A e mode x z else 0 := by
  by_cases ht : ∃ z : A.Alphabet hn N R c, symbol A e z = raw A x
  · have hc := ((symbol_iff A e x).mpr ht).2
    obtain ⟨z, hz⟩ := ht
    rw [Fintype.sum_eq_single z]
    · simp only [kernel, he, hc, implies_true, true_and, check_iff A e mode x z hz hcut hcap]
      congr 1
      exact prod_congr rfl fun j _ => entry_encode A R.1 mode _ hcut _ _ _ (congrFun hz j).symm
    · intro z' hn
      exact ite_eq_right fun h => hn (symbol_injective A e (h.1.trans hz.symm))
  · have hall (z : A.Alphabet hn N R c) : ¬ agrees A e mode x z := fun hz => ht ⟨z, hz.1⟩
    simp only [hall, ite_false, sum_const_zero, kernel]
    split_ifs with hk
    · have hb : ¬∀ j, ok A R.1 mode.cut (raw A x j) := by
        intro hv
        apply ht
        apply (symbol_iff A e x).mp
        exact ⟨hcut ▸ hv, fun s => (hk.1 s).trans (he s)⟩
      obtain ⟨j, hj⟩ := not_forall.mp hb
      apply prod_eq_zero (mem_univ j)
      exact ite_eq_right hj
    · rfl

end OAI.LinearAlgebra.MatrixExponent.Processor.PacketKernel
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Processor.PacketKernel

open Diagonal Classical Install
variable {F : Type} [Field F] {n h r d N p w t : ℕ} (A : Expansion F n h)
  {hn : 2 ≤ n} {R : A.Report r d} {c : Class r}

abbrev Given (p w t : ℕ) :=
  (Fin p × Bool × Spectral.Cube n × Fin h) ⊕ (A.I × Fin w) ⊕ PackCode.Index t
abbrev Private (p : ℕ) := Fin p × Code A

private def layout : Inputs A p w t ≃ Given A p w t ⊕ Private A p :=
  ((Equiv.prodSumDistrib _ _ _).sumCongr (.refl _)).trans
    ((Equiv.sumAssoc _ _ _).trans
      (((Equiv.refl _).sumCongr (Equiv.sumComm _ _)).trans (Equiv.sumAssoc _ _ _).symm))

def assemble (x : Given A p w t → Bool) (y : Private A p → Bool) : Inputs A p w t → Bool :=
  Sum.elim x y ∘ layout A

def closed (i : Fin n) (mode : Mode) (x : Given A p w t → Bool) : F :=
  ∑ y, kernel A i mode (assemble A x y)

theorem closed_net (i : Fin n) (pick : (Fin 2 → Bool) → Mode) (hp : p < 2 ^ w) :
    Weight F (fun x : Fin 2 ⊕ Given A p w (height A p) → Bool =>
      closed A i (pick (x ∘ Sum.inl)) (x ∘ Sum.inr))
      (rate A * (1 + p) * (1 + w) ^ 3 + p * Fintype.card (Code A)) := by
  let e := ((Equiv.refl (Fin 2)).sumCongr (layout (p := p) (w := w) (t := height A p) A)).trans
    (Equiv.sumAssoc _ _ _).symm
  have h := ((switched_net A i pick hp).rename e).sum_right
  rw [Fintype.card_prod, Fintype.card_fin] at h
  convert h using 1
  funext x
  unfold closed
  apply Finset.sum_congr rfl
  intro y _
  apply congrArg
  funext j
  change Sum.elim (x ∘ Sum.inr) y (layout A j) = Sum.elim x y ((Equiv.sumAssoc _ _ _).symm (.inr (layout A j)))
  cases layout A j <;> rfl

def stream (mode : Mode) (data : PackCode.Index t → Bool) (z : A.Alphabet hn N R c) : Prop :=
  mode.share = true → ∀ j, A.alphabetCode hn N R c z j = data (Fin.ofNat (2 ^ t) j.val)

def term (e : MemberOrder A hn R c p) (mode : Mode) (x : Given A p w t → Bool)
    (z : A.Alphabet hn N R c) : F :=
  ∏ j, modeValue A mode (z.1.val (e j)) R.1 (fun k => x (.inl (j, false, k)))
    (fun k => x (.inl (j, true, k))) (A.shared N R c) (z.2 (e j))

theorem closed_eq (e : MemberOrder A hn R c p) (mode : Mode) (x : Given A p w t → Bool)
    (hcut : mode.cut = A.shared N R c) (hcap : p * (prefixSize A + reserve A) ≤ 2 ^ t)
    (he : ∀ s, number (fun j => x (.inr (.inl (s, j)))) = (R.2 (c, s)).val) :
    closed A R.1 mode x = ∑ z : A.Alphabet hn N R c,
      if stream A mode (fun j => x (.inr (.inr j))) z then term A e mode x z else 0 := by
  have hh (y) := kernel_eq A e mode (assemble A x y) hcut hcap he
  unfold closed
  simp_rw [hh]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  rw [Fintype.sum_eq_single (Function.uncurry (symbol A e z))]
  · have hs : symbol A e z = raw A (assemble A x (Function.uncurry (symbol A e z))) := rfl
    have he : agrees A e mode (assemble A x (Function.uncurry (symbol A e z))) z ↔
        stream A mode (fun j => x (.inr (.inr j))) z := by
      simp only [agrees, ← hs, true_and]
      rfl
    simp only [he]
    rfl
  · intro y hy
    apply ite_eq_right
    intro h
    exact hy (congrArg Function.uncurry h.1.symm)

end OAI.LinearAlgebra.MatrixExponent.Processor.PacketKernel
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Processor.PacketKernel

open Finset Diagonal Classical
variable {F : Type} [Field F] {n h r d p w t : ℕ} (A : Expansion F n h)
  (hn : 2 ≤ n) (N : ℕ) (R : A.Report r d) (u : Worker r)

abbrev Incident :=
  {c : Class r // A.src hn N R (.inr c) = u ∨ A.dst hn N R (.inr c) = u}

private def chooseMode (l : Bool) (left right u : Worker r) : Mode :=
  if l then if left = right then .both else .side (decide (right = u)) else .joint

def modeAt (c : Class r) : Mode :=
  chooseMode (A.shared N R c) (A.src hn N R (.inr c)) (A.dst hn N R (.inr c)) u

theorem modeAt_cut (c : Class r) : (modeAt A hn N R u c).cut = A.shared N R c := by
  unfold modeAt chooseMode
  split_ifs <;> simp_all [Mode.cut]

theorem modeAt_share (c : Class r) :
    (modeAt A hn N R u c).share = true ↔ A.src hn N R (.inr c) ≠ A.dst hn N R (.inr c) := by
  unfold modeAt chooseMode
  split_ifs <;> simp_all [Mode.share, Expansion.src, Expansion.dst]

private theorem pieces (s : A.I) (i : Fin n) (x y : Block n h) (l : Bool)
    (v : Fin (A.width s i l) → Bool) (left right : Worker r)
    (hl : l = false → left = right) (hu : left = u ∨ right = u) :
    (∏ b : Bool, if (if b then right else left) = u then A.piece s i x y b l v else 1) =
      modeValue A (chooseMode l left right u) s i x y l v := by
  cases l
  · obtain rfl := hl rfl
    have h := hu.elim id id
    simp [h, Expansion.piece, modeValue]
  · by_cases he : left = right
    · subst right
      have h := hu.elim id id
      simp [chooseMode, h, Expansion.piece, modeValue, Expansion.value, mul_comm]
    · rcases hu with rfl | rfl <;> simp [chooseMode, he, Ne.symm he, Expansion.piece, modeValue]

private def contribution (a : A.Assignment hn N R) (c : Class r) : F :=
  ∏ b, if A.worker hn N R c b = u then A.half a c b else 1

def supplied (a : A.Assignment hn N R) (c : Class r) (e : MemberOrder A hn R c p)
    (x : Given A p w t → Bool) : Prop :=
  ∀ j b k, A.dst hn N R (.inl (((e j).val, k), b)) = u →
    x (.inl (j, b, k)) = A.rows a b (e j).val k

private theorem term_eq (a : A.Assignment hn N R) (c : Incident A hn N R u)
    (e : MemberOrder A hn R c.val p) (x : Given A p w t → Bool)
    (hx : supplied A hn N R u a c.val e x) :
    contribution A hn N R u a c.val = term A e (modeAt A hn N R u c.val) x (a (.inr c.val)) := by
  let z := a (.inr c.val)
  let f (b : Bool) (j : Fin p) :=
    A.piece (z.1.val (e j)) R.1 (fun k => x (.inl (j, false, k))) (fun k => x (.inl (j, true, k))) b
      (A.shared N R c.val) (z.2 (e j))
  have hb (b : Bool) : (if A.worker hn N R c.val b = u then A.half a c.val b else 1) =
      ∏ j, if A.worker hn N R c.val b = u then f b j else 1 := by
    by_cases he : A.worker hn N R c.val b = u
    · simp only [he, ite_true, Expansion.half]
      rw [← e.toEquiv.prod_comp]
      apply prod_congr rfl
      intro j _
      apply A.piece_local
      · intro k hk
        exact (hx j false k ((A.row_dst hn N R c.val (e j) k false b hk).trans he)).symm
      · intro k hk
        have ht : A.shared N R c.val = true → (!(k.1 R.1)) = b := fun h =>
          (show ∀ x y : Bool, x ≠ y → (!x) = y by decide) _ _ (hk h)
        exact (hx j true k ((A.row_dst hn N R c.val (e j) k true b ht).trans he)).symm
    · simp [he]
  unfold contribution term
  simp only [hb]
  rw [prod_comm]
  apply prod_congr rfl
  intro j _
  apply pieces
  · intro hs
    simp [Expansion.src, Expansion.dst, hs]
  · exact c.property

private theorem product_contribution (a : A.Assignment hn N R) :
    A.factor a u = ∏ c : Incident A hn N R u, contribution A hn N R u a c.val := by
  let s := univ.filter (fun c => A.src hn N R (.inr c) = u ∨ A.dst hn N R (.inr c) = u)
  rw [← prod_subtype s (by simp [s])]
  symm
  apply prod_subset (subset_univ _)
  intro c _ hc
  simp only [s, mem_filter, mem_univ, true_and, not_or] at hc
  unfold contribution
  apply prod_eq_one
  intro b _
  cases b <;> simp [Expansion.worker, hc]

abbrev Family := (c : Incident A hn N R u) → A.Alphabet hn N R c.val

theorem product_eq
    (e : (c : Incident A hn N R u) → MemberOrder A hn R c.val p)
    (x : Incident A hn N R u → Given A p w t → Bool)
    (a : Family A hn N R u → A.Assignment hn N R)
    (hcap : p * (prefixSize A + reserve A) ≤ 2 ^ t)
    (he : ∀ c s, number (fun j => x c (.inr (.inl (s, j)))) = (R.2 (c.val, s)).val)
    (ha : ∀ z c, a z (.inr c.val) = z c)
    (hx : ∀ z c, supplied A hn N R u (a z) c.val (e c) (x c)) :
    (∏ c, closed A R.1 (modeAt A hn N R u c.val) (x c)) =
      ∑ z : Family A hn N R u,
        if ∀ c, stream A (modeAt A hn N R u c.val) (fun j => x c (.inr (.inr j))) (z c)
        then A.factor (a z) u else 0 := by
  have hh (c) := closed_eq A (e c) (modeAt A hn N R u c.val) (x c)
    (modeAt_cut A hn N R u c.val) hcap (he c)
  simp_rw [hh]
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro z _
  have hf : A.factor (a z) u = ∏ c, term A (e c) (modeAt A hn N R u c.val) (x c) (z c) := by
    rw [product_contribution]
    apply prod_congr rfl
    intro c _
    rw [term_eq A hn N R u (a z) c _ _ (hx z c), ha]
  simp only [prod_ite_zero, mem_univ, forall_const, hf]

end OAI.LinearAlgebra.MatrixExponent.Processor.PacketKernel
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Processor.Vector.packed

open Coloring Diagonal.Links
variable {F S I : Type} [Field F] [Fintype I] {w R N c : ℕ} {inp : S → I → Bool}

private def test (u low sender relay mate idx limit here there : ℕ) :=
  let off := if u = low then (if here = 0 then 1 else 0) else 1
  let on := if relay = u then (if mate = u then 1 else (if here = there then 1 else 0)) else 1
  if sender = mate then off else if idx < limit then on else off

private theorem test_le (u l a v b k q x y : ℕ) : test u l a v b k q x y ≤ 1 := by
  simp only [test]
  split_ifs <;> decide

private theorem test_eq (u : Fin R) (q : Fin R → Fin R → ℕ) (t : ℕ → Bool) (p : Slot R N) :
    test u.val p.1.val.1.val (sender p).val (relay p).val (mate q p).val
      (Diagonal.Links.index q p) (q (sender p) (mate q p)) (t (address p).val).toNat
        (t (peer q p)).toNat = 1 ↔ relayCheck q u t p := by
  simp only [test, relayCheck, active, ← Fin.ext_iff]
  cases t (address p).val <;> cases t (peer q p) <;> simp <;> grind

private theorem test_net {u l a v b k q x y : Array S w}
    (hu : packed (U := raw I) F inp u c) (hl : packed (U := raw I) F inp l c)
    (ha : packed (U := raw I) F inp a c) (hv : packed (U := raw I) F inp v c)
    (hb : packed (U := raw I) F inp b c) (hk : packed (U := raw I) F inp k c)
    (hq : packed (U := raw I) F inp q c) (hx : packed (U := raw I) F inp x c)
    (hy : packed (U := raw I) F inp y c) (hu' : fits u) (hl' : fits l) (ha' : fits a)
    (hv' : fits v) (hb' : fits b) (hk' : fits k) (hq' : fits q) (hx' : fits x) (hy' : fits y) :
    packed (U := raw I) F inp (fun s i =>
      test (u s i) (l s i) (a s i) (v s i) (b s i) (k s i) (q s i) (x s i) (y s i)) (c + 114) := by
  have c0 := const (U := raw I) F inp (fun _ => 0) hu.width
  have c1 := const (U := raw I) F inp (fun _ => 1) hu.width
  have off := hu.choose_eq hl (hx.choose_eq c0 c1 c0 hx' (fun _ _ => Nat.two_pow_pos _)) c1 hu' hl'
  have on := hv.choose_eq hu (hb.choose_eq hu c1 (hx.choose_eq hy c1 c0 hx' hy') hb' hu') c1 hv' hu'
  exact (ha.choose_eq hb off (hk.select hq on off hk' hq') ha' hb').mono (by omega)

open Classical in

theorem valid [NeZero R] {q : S → Fin R → Fin R → ℕ} {u : S → Fin R}
    (hr : 2 ≤ R) (hn : 64 * R ^ 2 ≤ N) (hw : N ≤ 2 ^ w)
    (hs : ∀ s a b, q s a b = q s b a) (hq : ∀ s a, ∑ b, q s a b ≤ N / 64)
    (hcount : packed (U := raw I) F inp (matrix w q) c)
    (hskip : packed (U := raw I) F inp (matrix w (fun s => Diagonal.Links.skip (q s))) c)
    (hu : packed (U := raw I) F inp (fun s (_ : B w) => (u s).val) c)
    (t : Fin (N / 4) → I) :
    ∃ b : (I → Bool) → Unit → Bool, Install.BNet F b (2 ^ w * (100 + w) ^ (c + 416)) ∧
      ∀ s, b (inp s) () = decide (Diagonal.Links.valid (hs s) (hq s) hn (u s) (inp s ∘ t)) := by
  have hr' : R ≤ R ^ 2 := Nat.le_pow (by decide)
  have h2 : 1 < 2 ^ w := by omega
  have h1 : 1 ≤ w := Nat.one_le_iff_ne_zero.mpr (fun h => by simp [h] at h2)
  let _ : NeZero (N / 4) := ⟨by omega⟩
  let ix (j : B w) := t (Fin.ofNat (N / 4) j.val)
  let tape (s : S) (j : ℕ) := inp s (ix (Fin.ofNat (2 ^ w) j))
  have ht (s : S) : (fun i : Fin (N / 4) => tape s i.val) = inp s ∘ t := by
    funext i
    have hi : i.val < 2 ^ w := by omega
    have he : Fin.ofNat (N / 4) (Fin.ofNat (2 ^ w) i.val).val = i :=
      Fin.ext (by simp only [Fin.val_ofNat, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt i.isLt])
    simp only [tape, ix, he, Function.comp_apply]
  obtain ⟨p, hp, hcover, ha, hrelay, hj, hlo, haddr⟩ := relay_lanes hr hn hw hu
  obtain ⟨hm, hk, hlen, hpeer⟩ :=
    decode_slot hn hw hq (hcount.mono (by omega)) (hskip.mono (by omega)) ha hrelay hj
  have hbit := named F inp ix hu.width
  have hx := hbit.lookup haddr
  have hy := hbit.lookup hpeer
  have fit (a : S → B w → Fin R) : fits (fun s i => (a s i).val) :=
    fun s i => (a s i).isLt.trans_le (by omega)
  have hkey : fits (fun s i => Diagonal.Links.index (q s) (p s i)) :=
    fun _ _ => (index_lt_of_size _).trans_le hw
  have hq' (s) (a b : Fin R) : q s a b < 2 ^ w := by
    have hg := (Finset.single_le_sum (fun i _ => Nat.zero_le (q s a i)) (Finset.mem_univ b)).trans (hq s a)
    omega
  have hb (b : Bool) : b.toNat < 2 ^ w := by cases b <;> simp [h2]
  let f (s : S) (i : B w) :=
    let j := p s i
    test (u s).val j.1.val.1.val (sender j).val (relay j).val (mate (q s) j).val
      (Diagonal.Links.index (q s) j) (q s (sender j) (mate (q s) j)) (tape s (address j).val).toNat
      (tape s (peer (q s) j)).toNat
  have hf : packed (U := raw I) F inp f (c + 300 + 114) :=
    test_net (hu.mono (by omega)) (hlo.mono (by omega)) (ha.mono (by omega))
      (hrelay.mono (by omega)) (hm.mono (by omega)) (hk.mono (by omega))
      (hlen.mono (by omega)) (hx.mono (by omega)) (hy.mono (by omega))
      (fit _) (fit _) (fit _) (fit _) (fit _) hkey (fun s _ => hq' s _ _)
      (fun _ _ => hb _) (fun _ _ => hb _)
  obtain ⟨b, hb, he⟩ := conjunction h1 hf (fun s i => (test_le ..).trans_lt h2)
  refine ⟨b, hb, fun s => ?_⟩
  rw [he, decide_eq_decide, ← ht, valid_iff_check]
  constructor
  · intro h p' hp'
    obtain ⟨i, rfl⟩ := hcover s p' hp'
    exact (test_eq ..).mp (h i)
  · intro h i
    exact (test_eq ..).mpr (h _ (hp s i))

end OAI.LinearAlgebra.MatrixExponent.Processor.Vector.packed
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Processor

open Classical Diagonal Install Coloring
variable {F S I : Type} [Field F] [Fintype I] {N l n h r d w : ℕ}
  [LinearOrder (Name n r)] (A : Expansion F n h) (hn : 2 ≤ n)
  (fa : Machine.Ports N l l → Label n r)

structure Limits (A : Expansion F n h) (N r d w : ℕ) : Prop where
  large : 100000000 ≤ w
  cube : 2 ^ n ≤ w
  bits : N ≤ 2 ^ w
  pos : 0 < r
  power : r ^ (16 * n) ≤ 2 ^ w
  pairs : (3 * r) ^ 5 ≤ 2 ^ w
  selectors : Fintype.card A.I ≤ w
  charge : ∀ i z, 512 * A.chargeBits i z ≤ w
  packets : Fintype.card (Packet n r d) < (2 ^ w) ^ 8
  queries : Fintype.card (Query n r) ≤ 2 ^ w
  counts : Fintype.card (A.CountBit r d) ≤ 2 ^ w

private theorem capacity_bound {X Y Z w : ℕ} (hX : X ≤ 2 ^ w) (hY : Y ≤ 2 ^ w) (hZ : Z ≤ 2 ^ w) :
    X + 4 * 2 ^ w * w + Z * w + (X + 2 * Y + 2 ^ w * w ^ 48) ≤ 2 ^ w * (100 + w) ^ 49 := by
  have he : 1 + w ≤ (100 + w) ^ 48 :=
    (by omega : 1 + w ≤ 100 + w) |>.trans (Nat.le_pow (by decide : 0 < 48))
  have hp : w ^ 48 ≤ (100 + w) ^ 48 := by gcongr; omega
  calc
    _ ≤ 2 ^ w + 4 * 2 ^ w * w + 2 ^ w * w + (2 ^ w + 2 * 2 ^ w + 2 ^ w * w ^ 48) := by gcongr
    _ = 2 ^ w * (4 + 5 * w + w ^ 48) := by ring
    _ ≤ 2 ^ w * ((100 + w) ^ 48 * 6) := by apply Nat.mul_le_mul_left; omega
    _ ≤ _ := by rw [show (100 + w) ^ 49 = (100 + w) ^ 48 * (100 + w) from pow_succ ..]; gcongr; omega

theorem packed_lengths (hw : Limits A N r d w) (hi : Fintype.card I ≤ 2 ^ w)
    (inp : S → I → Bool) (idx : A.CountBit r d → I) (rep : S → A.Report r d) (i : Fin n)
    (hc : ∀ s, (rep s).1 = i) (he : ∀ s, inp s ∘ idx = A.countBits (rep s))
    (q : B w → Query n r) :
    Vector.packed (U := Vector.raw I) F inp
      (fun s j => addressSum A hn fa (rep s).1 (q j) (A.countBits (rep s))) 49 := by
  have hg := (addresses_size A hn fa i hw.large hw.bits hw.pos hw.power hw.cube hw.selectors
    (hw.charge i) hw.packets).1.pull idx
  refine Vector.packed.reshape _ q hg (capacity_bound hi hw.counts hw.queries) ?_
  intro s j b
  rw [he, hc]
  rfl

variable [Fintype F] {t B : ℕ} {P : Processor.Format N l t n r h}
  {M : Bank (Fin n)} {A hn} (C : Controller P A hn M B)

namespace Controller

def pairCount (R : P.Reports A hn B) : Fin (3 * r) → Fin (3 * r) → ℕ :=
  Links.count (Encoded.left (A.extraSrc hn N R.1 (Worker.index r) (Pin.src (P.route A hn B R)))
    (A.extraDst hn N R.1 (Worker.index r) (Pin.dst (P.route A hn B R))) (A.extraSize R.1))
    (Encoded.right (A.extraSrc hn N R.1 (Worker.index r) (Pin.src (P.route A hn B R)))
    (A.extraDst hn N R.1 (Worker.index r) (Pin.dst (P.route A hn B R))) (A.extraSize R.1))

omit [LinearOrder (Name n r)] in
include C in
theorem pairSum (R : P.Reports A hn B) (u : Fin (3 * r)) :
    ∑ v, pairCount R u v ≤ N / 64 :=
  Encoded.count_bound _ _ _
    (A.extra_bound hn N R.1 (Worker.index r) R.2.2 _ _ (C.pins R.1)) u

variable [NeZero (3 * r)] (hw : Limits A N r (B * P.count) w) (hi : Fintype.card I ≤ 2 ^ w)
  (inp : S → I → Bool) (idx : A.CountBit r (B * P.count) → I)
  (rep : S → P.Reports A hn B) (i : Fin n)
  (hc : ∀ s, (rep s).1.1 = i) (he : ∀ s, inp s ∘ idx = A.countBits (rep s).1)

omit [Fintype F] in
include hw hi hc he in
theorem packed_count :
    Vector.packed (U := Vector.raw I) F inp (Vector.matrix w (fun s => pairCount (rep s))) 49 := by
  let get (u : Coloring.B w) : Query n r :=
    ((Vector.atPair (3 * r) u).1, (Vector.atPair (3 * r) u).2, none)
  have hp := packed_lengths A hn P.colors hw hi inp idx (fun s => (rep s).1) i hc he get
  convert hp using 1
  funext s j
  unfold Vector.matrix get
  rw [addressSum_total]
  exact (grouping P.colors A hn (rep s).1).channels.count _ _

include C hw hi hc he in
theorem packed_skip :
    Vector.packed (U := Vector.raw I) F inp (Vector.matrix w (fun s => Links.skip (pairCount (rep s)))) 62 := by
  apply (packed_count hw hi inp idx rep i hc he).skip hw.pairs
  intro s u v
  have ht : pairCount (rep s) u v ≤ N / 64 :=
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)).trans (C.pairSum _ u)
  have := Nat.lt_two_pow_self (n := w)
  have := hw.large
  have := hw.bits
  omega

end Controller
end OAI.LinearAlgebra.MatrixExponent.Processor
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Processor
open Classical Diagonal Install

variable {F S I : Type} [Field F] [Fintype I] {N l n h r d w : ℕ}
  [LinearOrder (Name n r)] (A : Expansion F n h) (hn : 2 ≤ n)
  (fa : Machine.Ports N l l → Label n r)

include fa in
theorem packed_observe (hw : Limits A N r d w) (hi : Fintype.card I ≤ 2 ^ w)
    (inp : S → I → Bool) (idx : A.CountBit r d → I) (rep : S → A.Report r d) (i : Fin n)
    (hc : ∀ s, (rep s).1 = i) (he : ∀ s, inp s ∘ idx = A.countBits (rep s))
    (keys : Coloring.B w → Name n r) (f : Coloring.B w → Worker r → Worker r → ℕ) :
    Vector.packed (U := Vector.raw I) F inp (fun s j =>
      f j (descriptor A hn N (rep s) (keys j)).1 (descriptor A hn N (rep s) (keys j)).2.1) 49 := by
  let read (t : Fin r → Bool) (p : Coloring.B w × slots (word w)) :=
    let q := pairOf hn i t (keys p.1)
    digits w (f p.1 q.1 q.2) p.2
  have hr : Depends read 3 := by
    intro p
    obtain ⟨T, hT, h⟩ := support hn i (keys p.1)
    exact ⟨T, hT, fun x y he => by unfold read; rw [h x y he]⟩
  have hg := (addresses_size A hn fa i hw.large hw.bits hw.pos hw.power hw.cube hw.selectors
    (hw.charge i) hw.packets).2.pull idx
  apply Vector.packed.of_net _ (hg.comp (hr.bnet F))
  · have h₁ : r ≤ 2 ^ w := (Nat.le_pow (by omega : 0 < 16 * n)).trans hw.power
    have h₂ : 5 + 135 * w ≤ (100 + w) ^ 48 := by
      refine le_trans ?_ (Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 48))
      ring_nf
      omega
    have h₃ : w ^ 48 ≤ (100 + w) ^ 48 := by gcongr; omega
    simp only [Fintype.card_prod (Coloring.B w), Fintype.card_fin, card_slots, wd_word]
    calc
      _ ≤ 2 ^ w + 2 ^ w * w + (2 ^ w + 2 * 2 ^ w + 2 ^ w * w ^ 48 + (2 ^ w + 134 * (2 ^ w * w))) := by
        change _ + _ + (_ + 2 * Fintype.card (A.CountBit r d) + _ + (_ + 134 * _)) ≤ _
        have := hw.counts
        gcongr
      _ = 2 ^ w * (5 + 135 * w + w ^ 48) := by ring
      _ ≤ 2 ^ w * ((100 + w) ^ 48 * 2) := by apply Nat.mul_le_mul_left; omega
      _ ≤ _ := by rw [pow_succ (100 + w) 48]; gcongr; omega
  · intro s j k
    change read (A.groupFlags N i (inp s ∘ idx)) (j, k) = _
    simp only [read, he, ← hc s, pairOf_report]

end OAI.LinearAlgebra.MatrixExponent.Processor
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Processor.Controller

open Diagonal Install Classical OAI.LinearAlgebra.MatrixExponent.Processor.Vector
variable {F : Type} [Field F] [Fintype F] {N l d B n r h w : ℕ}
  {A : Expansion F n h} {hn : 2 ≤ n} {P : Format N l d n r h} {M : Bank (Fin n)}
  (C : Controller P A hn M B)

structure Invocation (i : Fin n) where
  site : Fin (3 * r)
  script : M.Bits F → Bool
  report : P.Reports A hn B
  physical : Fin (N / 4) → Bool
  cut : report.val.1 = i
  feasible : A.feasible hn report.val

variable {i : Fin n}

def input (s : Invocation (P := P) (A := A) (hn := hn) (M := M) (B := B) i) :
    Machine.Ports N l l → Bool :=
  Sum.elim (C.code (some (s.site, s.script)))
    (Sum.elim (A.encodeReport hn N r (B * P.count) l C.fits (some s.report)) s.physical)

def countPort (c : A.CountBit r (B * P.count)) : Machine.Ports N l l :=
  .inr (.inl (A.reportPort _ _ _ C.fits (.inr (.inr c))))

theorem counts_eq (s : Invocation (P := P) (A := A) (hn := hn) (M := M) (B := B) i) :
    C.input s ∘ C.countPort = A.countBits s.report.val :=
  funext fun j => A.encodeReport_count _ _ _ _ _ _ _ j

theorem worker_net (hi : Fintype.card (Machine.Ports N l l) ≤ 2 ^ w)
    (hr : 3 * r ≤ 2 ^ w) :
    packed (U := raw _) F (C.input (i := i)) (fun s (_ : Coloring.B w) => s.site.val) 5 := by
  let read : Fin (3 * r) → Machine.Ports N l l :=
    fun j => .inl (M.literalPort F l r C.literal (.inr (.inl j)))
  let f (x : Machine.Ports N l l → Bool) (t : Unit × slots (word w)) :=
    digits w (∑ j, if x (read j) then j.val else 0) t.2
  have hn := (BNet.pull (Register.weighted F w (fun j : Fin (3 * r) => j.val)) read).rename
    (.refl _) (Equiv.uniqueProd _ Unit).symm
  apply packed.reshape f (fun _ => ()) hn
  · simp only [Fintype.card_unit, Fintype.card_fin]
    have he : 1 ≤ 2 ^ w := Nat.one_le_pow _ _ (by decide)
    have hs : 50000 * (w + 1) ≤ (100 + w) ^ 5 := by ring_nf; omega
    have hc := Nat.mul_le_mul_left (2 ^ w) hs
    nlinarith only [hc, hr, hi, he, Nat.mul_le_mul_right w hr, Nat.mul_le_mul_right w he]
  · intro s j b
    simp only [f, input, read, Sum.elim_inl, code, Bank.literalCode_worker, decide_eq_true_eq,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]

omit [Fintype F] in
theorem pairSymm (R : P.Reports A hn B) (u v : Fin (3 * r)) : pairCount R u v = pairCount R v u :=
  Links.count_symm _ _ _ _

variable [NeZero (3 * r)] [LinearOrder (Name n r)]

def relay (s : Invocation (P := P) (A := A) (hn := hn) (M := M) (B := B) i) :=
  Links.valid (pairSymm s.report) (C.pairSum s.report) C.links s.site s.physical

theorem relay_net (hw : Limits A N r (B * P.count) w)
    (hi : Fintype.card (Machine.Ports N l l) ≤ 2 ^ w) (i : Fin n) :
    ∃ t : (Machine.Ports N l l → Bool) → Unit → Bool,
      BNet F t (2 ^ w * (100 + w) ^ (62 + 416)) ∧ ∀ s, t (C.input (i := i) s) () = decide (C.relay s) := by
  let X := Invocation (P := P) (A := A) (hn := hn) (M := M) (B := B) i
  have hg := packed_count hw hi C.input C.countPort (fun s : X => s.report) i Invocation.cut (C.counts_eq)
  have hs := C.packed_skip hw hi C.input C.countPort (fun s : X => s.report) i Invocation.cut (C.counts_eq)
  have hr := hw.pos
  have he := C.worker_net (i := i) hi ((Nat.le_pow (by decide : 0 < 5)).trans hw.pairs)
  obtain ⟨f, hf, hf'⟩ := packed.valid (u := fun s : X => s.site) (c := 62) (by omega)
    C.links hw.bits (fun s : X => pairSymm s.report) (fun s : X => C.pairSum s.report)
    (hg.mono (by decide)) hs (he.mono (by decide)) (fun j => .inr (.inr j))
  exact ⟨f, hf, fun s => hf' s⟩

end OAI.LinearAlgebra.MatrixExponent.Processor.Controller
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Processor.Controller

open Classical Diagonal
variable {F : Type} [Field F] [Fintype F] {N l n d r h B : ℕ}
  {P : Format N l d n r h} {M : Bank (Fin n)} {A : Expansion F n h}
  {hn : 2 ≤ n} (C : Controller P A hn M B) {i : Fin n}

abbrev Bit (P : Format N l d n r h) (B : ℕ) := Pin N l l r ⊕ (Position n r (B * P.count) h × Bool)
abbrev Edge (P : Format N l d n r h) (B : ℕ) := Pin N l l r ⊕ Expansion.Edge n r (B * P.count) h

def wrap : Bit P B → Edge P B
  | .inl q => .inl q
  | .inr q => .inr (.inl q)

abbrev source (s : (Invocation (P := P) (A := A) (hn := hn) (M := M) (B := B) i)) := A.extraSrc hn N s.report.1 (Worker.index r) (Pin.src (P.route A hn B s.report))
abbrev target (s : (Invocation (P := P) (A := A) (hn := hn) (M := M) (B := B) i)) := A.extraDst hn N s.report.1 (Worker.index r) (Pin.dst (P.route A hn B s.report))
abbrev width (s : (Invocation (P := P) (A := A) (hn := hn) (M := M) (B := B) i)) : Edge P B → ℕ := A.extraSize s.report.1
abbrev workerAt (s : (Invocation (P := P) (A := A) (hn := hn) (M := M) (B := B) i)) := (Worker.index r).symm s.site
abbrev incident (s : (Invocation (P := P) (A := A) (hn := hn) (M := M) (B := B) i)) (e : Edge P B) := source s e = s.site ∨ target s e = s.site

def receive (s : (Invocation (P := P) (A := A) (hn := hn) (M := M) (B := B) i)) (z : Encoded.Bits (source s) (target s) (width s)) (he : incident s z.1.val) :=
  s.physical (Encoded.location (source s) (target s) (width s)
    (A.extra_bound hn N s.report.1 (Worker.index r) s.report.2.2 _ _ (C.pins s.report.1))
    C.links (C.number s.report) s.site z he)

def physicalBit (s : (Invocation (P := P) (A := A) (hn := hn) (M := M) (B := B) i)) (e : Edge P B) (j : ℕ) : Bool :=
  if h : source s e ≠ target s e ∧ incident s e ∧ j < width s e then
    C.receive s ⟨⟨e, h.1⟩, ⟨j, h.2.2⟩⟩ h.2.1 else false

abbrev LocalBit (s : (Invocation (P := P) (A := A) (hn := hn) (M := M) (B := B) i)) := {q : Bit P B // incident s (wrap q)}

def fullBit (s : (Invocation (P := P) (A := A) (hn := hn) (M := M) (B := B) i)) (x : LocalBit s → Bool) (q : Bit P B) :=
  if h : incident s (wrap q) then x ⟨q, h⟩ else false

def Matches (s : (Invocation (P := P) (A := A) (hn := hn) (M := M) (B := B) i)) (x : LocalBit s → Bool) : Prop :=
  ∀ q, source s (wrap q.val) ≠ target s (wrap q.val) → x q = C.physicalBit s (wrap q.val) 0

abbrev Classes (s : (Invocation (P := P) (A := A) (hn := hn) (M := M) (B := B) i)) := PacketKernel.Incident A hn N s.report.1 (workerAt s)
abbrev Symbols (s : (Invocation (P := P) (A := A) (hn := hn) (M := M) (B := B) i)) := PacketKernel.Family A hn N s.report.1 (workerAt s)
abbrev Local (s : (Invocation (P := P) (A := A) (hn := hn) (M := M) (B := B) i)) :=
  Encoded.Local (source s) (target s) (A.ExtraSymbol hn N s.report.1) s.site

omit [Fintype F] in
theorem class_here (s : (Invocation (P := P) (A := A) (hn := hn) (M := M) (B := B) i)) (c : Class r) : incident s (.inr (.inr c)) ↔
    A.src hn N s.report.1 (.inr c) = workerAt s ∨ A.dst hn N s.report.1 (.inr c) = workerAt s := by
  simp only [workerAt, incident, source, target, Expansion.extraSrc, Expansion.extraDst,
    Function.comp_apply, Sum.elim_inr, Equiv.eq_symm_apply]

def localEquiv (s : (Invocation (P := P) (A := A) (hn := hn) (M := M) (B := B) i)) : (LocalBit s → Bool) × Symbols s ≃ Local s where
  toFun y
    | ⟨.inl j, h⟩ => y.1 ⟨.inl j, h⟩
    | ⟨.inr (.inl j), h⟩ => y.1 ⟨.inr j, h⟩
    | ⟨.inr (.inr c), h⟩ => y.2 ⟨c, (class_here s c).mp h⟩
  invFun x := (fun
    | ⟨.inl j, h⟩ => x ⟨.inl j, h⟩
    | ⟨.inr j, h⟩ => x ⟨.inr (.inl j), h⟩,
    fun c => x ⟨.inr (.inr c.val), (class_here s _).mpr c.property⟩)
  left_inv y := by
    apply Prod.ext
    · funext k; rcases k with ⟨j|j, h⟩ <;> rfl
    · rfl
  right_inv x := by funext k; rcases k with ⟨j|j|j, h⟩ <;> rfl

end OAI.LinearAlgebra.MatrixExponent.Processor.Controller
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Processor

open Diagonal Spectral Classical Finset
abbrev SlotKey (n r : ℕ) := Template n r × Cube n × Bool

namespace SlotKey
variable {n r h t : ℕ}

def key (p : Position n r t h × Bool) : SlotKey n r := (p.1.1.1, p.1.2.1, p.2)
def atRow (k : SlotKey n r) (i : Fin t) (j : Fin h) : Position n r t h × Bool :=
  (((k.1, i), k.2.1, j), k.2.2)

def label (k : SlotKey n r) := corner k.1 (if k.2.2 then Cube.flip univ k.2.1 else k.2.1)

variable (hn : 2 ≤ n) (i : Fin n)

def focus (u : Worker r) (k : SlotKey n r) : Fin r :=
  match u with
  | .home _ => k.label i
  | .station _ => k.label (other hn i)
  | .packet _ => k.1.1 (other hn i)

abbrev Visible (u : Worker r) := {k : SlotKey n r // focus hn i u k = Layout.symbol u}

private theorem template_uniform (j : Fin n) (b : Bool) (g : Fin r) :
    multiplicity (fun t : Template n r => group t j b) g * r = Fintype.card (Template n r) := by
  have h := group_uniform (d := 1) j b g
  let e := Equiv.prodUnique (Template n r) (Fin 1)
  have hf : multiplicity (fun t : Packet n r 1 => group t.1 j b) g =
      multiplicity (fun t : Template n r => group t j b) g :=
    Fintype.card_congr (e.subtypeEquiv (fun _ => Iff.rfl))
  rwa [hf, Fintype.card_congr e] at h

theorem visible_uniform (u : Worker r) :
    Fintype.card (Visible hn i u) * r = Fintype.card (SlotKey n r) := by
  have h (x : Cube n × Bool) :
      multiplicity (fun t : Template n r => focus hn i u (t, x)) (Layout.symbol u) * r =
        Fintype.card (Template n r) := by
    cases u with
    | home g => exact template_uniform i ((if x.2 then Cube.flip univ x.1 else x.1) i) g
    | station g =>
      exact template_uniform (other hn i)
          ((if x.2 then Cube.flip univ x.1 else x.1) (other hn i)) g
    | packet g => exact template_uniform (other hn i) false g
  have he : Fintype.card (Visible hn i u) =
      ∑ x : Cube n × Bool, multiplicity (fun t : Template n r => focus hn i u (t, x)) (Layout.symbol u) := by
    simp only [Visible, Diagonal.multiplicity, Fintype.card_subtype]
    have hw (p : SlotKey n r → Prop) [DecidablePred p] :
        (univ.filter p).card = ∑ x, if p x then 1 else 0 := by simp
    rw [hw, Fintype.sum_prod_type, sum_comm]
    simp
  rw [he, sum_mul]
  simp only [h, sum_const, card_univ, nsmul_eq_mul, Nat.cast_id]
  rw [Fintype.card_prod (Template n r), mul_comm]

def count (n r : ℕ) := Fintype.card (SlotKey n r) / r

def enumerate (u : Worker r) : Fin (count n r) ≃ Visible hn i u :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_fin, count, ← visible_uniform hn i u]
    exact Nat.mul_div_cancel _ (Layout.symbol u).pos)

variable {F : Type} [Field F] (A : Expansion F n h) (N : ℕ) (R : A.Report r t)

theorem visible_src (q : Position n r t h × Bool) :
    let u := A.src hn N R (.inl q)
    focus hn R.1 u (key q) = Layout.symbol u := by
  rcases q with ⟨p, b⟩
  simp only [Expansion.src, Expansion.owner]
  split <;> rfl

theorem visible_dst (q : Position n r t h × Bool) :
    let u := A.dst hn N R (.inl q)
    focus hn R.1 u (key q) = Layout.symbol u := by
  rcases q with ⟨p, b⟩
  simp only [Expansion.dst]
  split
  · exact visible_src hn A N R (p, b)
  · rfl

end SlotKey
end OAI.LinearAlgebra.MatrixExponent.Processor
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Processor.Controller

open Classical Diagonal
variable {F : Type} [Field F] [Fintype F] {N l n d r h B : ℕ}
  {P : Format N l d n r h} {M : Bank (Fin n)} {A : Expansion F n h}
  {hn : 2 ≤ n} (C : Controller P A hn M B) {i : Fin n}
  (s : Invocation (P := P) (A := A) (hn := hn) (M := M) (B := B) i)

abbrev Received (v : Local s) :=
  Encoded.receives (source s) (target s) (A.ExtraSymbol hn N s.report.1) (width s)
    (A.extraCode hn N s.report.1)
    (A.extra_bound hn N s.report.1 (Worker.index r) s.report.2.2 _ _ (C.pins s.report.1))
    C.links (C.number s.report) s.site s.physical v

private theorem received_iff (v : Local s) :
    C.Received s v ↔ ∀ (e : Edge P B) (he : incident s e), source s e ≠ target s e →
      ∀ j, A.extraCode hn N s.report.1 e (v ⟨e, he⟩) j = C.physicalBit s e j.val := by
  have atBit (e : Edge P B) (hi : incident s e) (he : source s e ≠ target s e)
      (j : Fin (width s e)) : C.physicalBit s e j.val = C.receive s ⟨⟨e, he⟩, j⟩ hi := by
    rw [physicalBit, dite_eq_left ⟨he, hi, j.isLt⟩]
  constructor
  · intro h e hi he j
    rw [atBit e hi he j]
    exact h ⟨e, he⟩ hi j
  · rintro h ⟨e, he⟩ hi j
    exact (h e hi he j).trans (atBit e hi he j)

def streams (z : Symbols s) : Prop :=
  ∀ c : Classes s, A.src hn N s.report.1 (.inr c.val) ≠ A.dst hn N s.report.1 (.inr c.val) →
    ∀ j, A.alphabetCode hn N s.report.1 c.val (z c) j = C.physicalBit s (.inr (.inr c.val)) j.val

theorem received_split (x : LocalBit s → Bool) (z : Symbols s) :
    C.Received s (localEquiv s (x, z)) ↔ C.Matches s x ∧ C.streams s z := by
  rw [received_iff]
  constructor
  · intro h
    constructor
    · rintro ⟨e|e, hi⟩ he
      · exact h (.inl e) hi he (0 : Fin 1)
      · exact h (.inr (.inl e)) hi he (0 : Fin 1)
    · intro c he j
      exact h (.inr (.inr c.val)) ((class_here s _).mpr c.2) ((Worker.index r).injective.ne he) j
  · rintro ⟨hx, hz⟩ (e|e|c) hi he j
    · change Fin 1 at j
      rw [Fin.eq_zero j]
      exact hx ⟨.inl e, hi⟩ he
    · change Fin 1 at j
      rw [Fin.eq_zero j]
      exact hx ⟨.inr e, hi⟩ he
    · exact hz ⟨c, (class_here s c).mp hi⟩ (fun h => he (congrArg (Worker.index r) h)) j

omit [Fintype F] in
theorem symbols_exist :
    Nonempty ((e : Edge P B) → A.ExtraSymbol hn N s.report.1 e) :=
  (A.feasible_symbols hn s.report.1 N).mp s.feasible

def extendLocal (x : LocalBit s → Bool) (z : Symbols s) (e : Edge P B) :
    A.ExtraSymbol hn N s.report.1 e :=
  if he : incident s e then localEquiv s (x, z) ⟨e, he⟩ else (choice (symbols_exist s)) e

def localAssignment (x : LocalBit s → Bool) (z : Symbols s) : A.Assignment hn N s.report.1 :=
  fun e => extendLocal s x z (.inr e)

omit [Fintype F] in
theorem assigned_class (x : LocalBit s → Bool) (z : Symbols s) (c : Classes s) :
    localAssignment s x z (.inr c.val) = z c := by
  unfold localAssignment extendLocal
  rw [dite_eq_left ((class_here s c.val).mpr c.2)]
  rfl

omit [Fintype F] in
theorem fullBit_at (x : LocalBit s → Bool) (q : Bit P B) (he : incident s (wrap q)) :
    fullBit s x q = x ⟨q, he⟩ := by rw [fullBit, dite_eq_left he]

omit [Fintype F] in
theorem assigned_row (x : LocalBit s → Bool) (z : Symbols s) (p : Position n r (B * P.count) h × Bool)
    (hp : incident s (.inr (.inl p))) :
    localAssignment s x z (.inl p) = fullBit s x (.inr p) := by
  unfold localAssignment extendLocal
  rw [dite_eq_left hp, fullBit_at s x (.inr p) hp]
  rfl

end OAI.LinearAlgebra.MatrixExponent.Processor.Controller
end
end

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Processor.PacketKernel
open Diagonal Classical
variable {F : Type} [Field F] {n h r d : ℕ}

abbrev OrderedTemplate (n r : ℕ) := Lex (Lex (Label n r) × Lex (Label n r))

def templateClass (hn : 2 ≤ n) (i : Fin n) (p : Template n r) : Class r :=
  (group p i false, group p i true, group p (other hn i) false)

abbrev Templates (hn : 2 ≤ n) (i : Fin n) (c : Class r) :=
  {s : OrderedTemplate n r // templateClass hn i s = c}

def templates (n r : ℕ) := (r ^ n) ^ 2 / r ^ 3

theorem templates_uniform (hn : 2 ≤ n) (i : Fin n) (c : Class r) :
    Fintype.card (Templates hn i c) * r ^ 3 = (r ^ n) ^ 2 := by
  let a : Key n := (i, false)
  let b : {j // j ≠ a} := ⟨(i, true), by simp [a]⟩
  let z : {j // j ≠ b} := ⟨⟨(other hn i, false), by simp [a, (other_ne hn i).symm]⟩,
    by intro he; have := congrArg (fun j => j.val.2) he; contradiction⟩
  let Z := {j // j ≠ z} → Fin r
  let e₁ := (symbols n r).trans (Equiv.funSplitAt a (Fin r))
  let e₂ := ((Equiv.funSplitAt b (Fin r)).trans
    ((Equiv.refl _).prodCongr (Equiv.funSplitAt z (Fin r)))).trans (Equiv.prodAssoc _ _ _).symm
  let e : Template n r ≃ Class r × Z :=
    (e₁.trans ((Equiv.refl _).prodCongr e₂)).trans (Equiv.prodAssoc _ _ _).symm
  have he (t) : (e t).1 = templateClass hn i t := rfl
  let f : Templates hn i c ≃ Z :=
    { toFun := fun t => (e t.val).2
      invFun := fun j => ⟨e.symm (c, j), by rw [← he, e.apply_symm_apply]⟩
      left_inv := fun t => Subtype.ext (e.symm_apply_eq.mpr (Prod.ext t.2.symm rfl))
      right_inv := fun j => congrArg Prod.snd (e.apply_symm_apply (c, j)) }
  rw [Fintype.card_congr f]
  have hc : Fintype.card (Class r) = r ^ 3 := by simp [Class]; ring
  have ht : Fintype.card (Template n r) = (r ^ n) ^ 2 := by simp [Template, Label, pow_two]
  rw [← ht, Fintype.card_congr e, Fintype.card_prod, hc, mul_comm]

theorem card_templates (hn : 2 ≤ n) (i : Fin n) (c : Class r) :
    Fintype.card (Templates hn i c) = templates n r :=
  Nat.eq_div_of_mul_eq_left (pow_ne_zero _ c.1.pos.ne') (templates_uniform hn i c)

def templateIndex (hn : 2 ≤ n) (i : Fin n) (c : Class r) :
    Fin (templates n r) ≃o Templates hn i c :=
  Fintype.orderIsoFinOfCardEq _ (card_templates hn i c)

variable (A : Expansion F n h) (hn : 2 ≤ n) (R : A.Report r d) (c : Class r)

private def separate : A.Members hn R c ≃ Templates hn R.1 c × Fin d where
  toFun p := (⟨p.1.1, p.2⟩, p.1.2)
  invFun p := ⟨(p.1.val, p.2), p.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem member_count : Fintype.card (A.Members hn R c) = templates n r * d := by
  rw [Fintype.card_congr (separate A hn R c), Fintype.card_prod, card_templates, Fintype.card_fin]

theorem members_uniform :
    Fintype.card (A.Members hn R c) * r ^ 3 = Fintype.card (Packet n r d) := by
  rw [member_count, ← card_templates hn R.1 c, mul_right_comm, templates_uniform hn R.1 c]
  simp [Packet, Template, Label, pow_two]

private theorem row_major_le {k : ℕ} (x y : Fin k) (i j : Fin d) :
    finProdFinEquiv (x, i) ≤ finProdFinEquiv (y, j) ↔ x < y ∨ x = y ∧ i ≤ j := by
  have lt (x y : Fin k) (i j : Fin d) (h : x < y) :
      finProdFinEquiv (x, i) < finProdFinEquiv (y, j) := by
    change i.val + d * x.val < j.val + d * y.val
    have := Nat.mul_le_mul_left d (show x.val + 1 ≤ y.val from h)
    rw [mul_add, mul_one] at this
    omega
  rcases lt_trichotomy x y with h | rfl | h
  · exact iff_of_true (lt _ _ _ _ h).le (.inl h)
  · simp only [lt_self_iff_false, true_and, false_or, Fin.le_iff_val_le_val,
      finProdFinEquiv_apply_val, add_le_add_iff_right]
  · exact iff_of_false (lt _ _ _ _ h).not_ge (by omega)

def memberIndex : MemberOrder A hn R c (templates n r * d) where
  toEquiv := (finProdFinEquiv.symm.trans ((templateIndex hn R.1 c).toEquiv.prodCongr (.refl _))).trans
    (separate A hn R c).symm
  map_rel_iff' := by
    intro a b
    obtain ⟨⟨x, i⟩, rfl⟩ := finProdFinEquiv.surjective a
    obtain ⟨⟨y, j⟩, rfl⟩ := finProdFinEquiv.surjective b
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
    let e := templateIndex hn R.1 c
    change toLex ((e x).val, i) ≤ toLex ((e y).val, j) ↔ _
    rw [Prod.Lex.toLex_le_toLex, row_major_le]
    have hh : (e x).val < (e y).val ↔ x < y := e.lt_iff_lt
    simp only [hh, Subtype.val_inj, e.injective.eq_iff]

theorem memberIndex_div_mod (j : Fin (templates n r * d)) :
    (memberIndex A hn R c j).val =
      ((templateIndex hn R.1 c j.divNat).val, j.modNat) := rfl

end OAI.LinearAlgebra.MatrixExponent.Processor.PacketKernel
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Processor.PacketKernel
open Diagonal

abbrev Spot (r : ℕ) := Fin 3 × Fin r × Fin r

theorem card_spot (r : ℕ) : Fintype.card (Spot r) = 3 * r ^ 2 := by simp [Spot, pow_two]

variable {r : ℕ}

def candidate (u : Worker r) (j : Spot r) : Class r :=
  if j.1 = 0 then (Layout.symbol u, j.2) else
  if j.1 = 1 then (j.2.1, Layout.symbol u, j.2.2) else (j.2.1, j.2.2, Layout.symbol u)

def locate (u : Worker r) (c : Class r) : Spot r :=
  if c.1 = Layout.symbol u then (0, c.2) else
  if c.2.1 = Layout.symbol u then (1, c.1, c.2.2) else (2, c.1, c.2.1)

variable {F : Type} [Field F] {n h d : ℕ}
  (A : Expansion F n h) (hn : 2 ≤ n) (N : ℕ) (R : A.Report r d) (u : Worker r)

private theorem candidate_locate (c : Incident A hn N R u) :
    candidate u (locate u c.val) = c.val := by
  obtain ⟨⟨x, y, z⟩, he⟩ := c
  have h : x = Layout.symbol u ∨ y = Layout.symbol u ∨ z = Layout.symbol u := by
    simp only [Expansion.src, Expansion.dst] at he
    split_ifs at he <;> rcases he with rfl | rfl <;> simp [Layout.symbol]
  unfold locate
  split_ifs <;> simp_all [candidate]

def index : Incident A hn N R u ↪ Spot r where
  toFun := fun c => locate u c.val
  inj' := fun c d h => Subtype.ext <|
    (candidate_locate A hn N R u c).symm.trans
      ((congrArg (candidate u) h).trans (candidate_locate A hn N R u d))

@[simp] theorem candidate_index (c : Incident A hn N R u) :
    candidate u (index A hn N R u c) = c.val :=
  candidate_locate A hn N R u c

def active (j : Spot r) : Prop :=
  let c := candidate u j
  (A.src hn N R (.inr c) = u ∨ A.dst hn N R (.inr c) = u) ∧ locate u c = j

theorem active_iff (j : Spot r) :
    active A hn N R u j ↔ ∃ c, index A hn N R u c = j := by
  constructor
  · rintro ⟨hc, hj⟩
    exact ⟨⟨candidate u j, hc⟩, hj⟩
  · rintro ⟨c, rfl⟩
    unfold active
    rw [candidate_index]
    exact ⟨c.property, rfl⟩

end OAI.LinearAlgebra.MatrixExponent.Processor.PacketKernel
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Processor.PacketKernel
open Diagonal Install Classical Finset

def Mode.bits (s : Mode) (j : Fin 2) : Bool :=
  if j = 0 then s.share else match s with
    | .side x => x
    | .both => true
    | .joint => false

def Mode.read (x : Fin 2 → Bool) : Mode :=
  if x 0 then .side (x 1) else if x 1 then .both else .joint

@[simp] theorem Mode.read_bits (s : Mode) : Mode.read s.bits = s := by
  cases s <;> rfl

variable {F : Type} [Field F] {n h p w r d N : ℕ} (A : Expansion F n h)

abbrev Frame (p w : ℕ) := Unit ⊕ Fin 2 ⊕ Given A p w (height A p)

def frame (i : Fin n) (x : Frame A p w → Bool) :=
  if x (.inl ()) then closed A i (Mode.read (fun j => x (.inr (.inl j))))
    (fun j => x (.inr (.inr j))) else 1

def batch (i : Fin n) (x : Spot r × Frame A p w → Bool) :=
  ∏ j, frame A i (fun k => x (j, k))

def frameRate := 4 + Fintype.card (Bool × Spectral.Cube n × Fin h) +
  Fintype.card A.I + 2 * rowSize A

theorem frame_width : Fintype.card (Frame A p w) ≤ frameRate A * (1 + p) * (1 + w) := by
  have hh := (height_bounds A p).2
  simp only [Frame, Given, PackCode.Index, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_unit, frameRate]
  ring_nf at hh ⊢
  omega

def batchRate := 3000 * (rate A + Fintype.card (Code A) + frameRate A)

theorem batch_net (i : Fin n) (hp : p < 2 ^ w) :
    Weight F (batch (p := p) (w := w) (r := r) A i)
      (batchRate A * r ^ 2 * (1 + p) * (1 + w) ^ 3) := by
  have k := (closed_net A i Mode.read hp).branch
  have hf : Weight F (frame (p := p) (w := w) A i)
      (1000 * (rate A + Fintype.card (Code A) + frameRate A) * (1 + p) * (1 + w) ^ 3) := by
    apply k.mono
    have hh := frame_width (p := p) (w := w) A
    rw [Fintype.card_sum, Fintype.card_unit] at hh
    ring_nf at hh ⊢
    omega
  have ht := Weight.sigma_prod (fun _ : Spot r => frame A i) (fun _ => hf)
  convert ht.rename (Equiv.sigmaEquivProd _ _) using 1 <;> try rfl
  simp only [sum_const, card_univ, nsmul_eq_mul, Nat.cast_id, card_spot, batchRate]
  ring

theorem batch_eq (hn : 2 ≤ n) (R : A.Report r d) (u : Worker r)
    (x : Spot r × Frame A p w → Bool)
    (ha : ∀ j, x (j, .inl ()) = true ↔ active A hn N R u j)
    (hm : ∀ c, Mode.read (fun j => x (index A hn N R u c, .inr (.inl j))) =
      modeAt A hn N R u c.val) :
    batch A R.1 x = ∏ c : Incident A hn N R u,
      closed A R.1 (modeAt A hn N R u c.val) (fun j => x (index A hn N R u c, .inr (.inr j))) := by
  let idx := index A hn N R u
  have h₀ (j : Spot r) (hj : ¬∃ c, idx c = j) : frame A R.1 (fun k => x (j, k)) = 1 := by
    have h : x (j, .inl ()) ≠ true := fun h => hj ((active_iff A hn N R u j).mp ((ha j).mp h))
    exact ite_eq_right h
  unfold batch
  rw [prod_padded idx _ h₀]
  apply prod_congr rfl
  intro c _
  have h := (ha (idx c)).mpr ((active_iff A hn N R u _).mpr ⟨c, rfl⟩)
  simp only [frame, h, ite_true, idx, hm]

end OAI.LinearAlgebra.MatrixExponent.Processor.PacketKernel
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Processor

open Diagonal Coloring Classical
variable {F S I : Type} [Field F] [Fintype I] {N l n h r d w c : ℕ}
  [LinearOrder (Name n r)] (A : Expansion F n h) (hn : 2 ≤ n)
  (fa : Machine.Ports N l l → Label n r)

def request (N : ℕ) (R : A.Report r d) (j : Name n r) : Query n r :=
  (Worker.index r (descriptor A hn N R j).1, Worker.index r (descriptor A hn N R j).2.1, some j)

def baseAddress (R : A.Report r d) (j : Name n r) : ℕ :=
  addressSum A hn fa R.1 (request A hn N R j) (A.countBits R)

variable (hw : Limits A N r d w) (hi : Fintype.card I ≤ 2 ^ w)
  (inp : S → I → Bool) (idx : A.CountBit r d → I) (rep : S → A.Report r d) (i : Fin n)
  (hc : ∀ s, (rep s).1 = i) (he : ∀ s, inp s ∘ idx = A.countBits (rep s))
  (keys : S → B w → Name n r) (row : Name n r ↪ B w)
  (hk : Vector.packed (U := Vector.raw I) F inp (fun s j => (row (keys s j)).val) c)

include hw hi hc he hk fa in
theorem packed_request (f : Query n r → ℕ) :
    Vector.packed (U := Vector.raw I) F inp
      (fun s j => f (request A hn N (rep s) (keys s j))) (max 49 c + 10) := by
  have : Nonempty (Fin r) := ⟨⟨0, hw.pos⟩⟩
  have : Nonempty (Name n r) := ⟨.inl (.inr (fun _ => ⟨0, hw.pos⟩))⟩
  apply Vector.packed.fetch keys row (fun s j => f (request A hn N (rep s) j)) hk
  intro t
  exact packed_observe A hn fa hw hi inp idx rep i hc he t
    (fun j u v => f (Worker.index r u, Worker.index r v, some (t j)))

include hw hi hc he hk in
theorem packed_base :
    Vector.packed (U := Vector.raw I) F inp
      (fun s j => baseAddress A hn fa (rep s) (keys s j)) (max 49 c + 20) := by
  have : Nonempty (Fin (3 * r)) := ⟨⟨0, Nat.mul_pos (by decide) hw.pos⟩⟩
  obtain ⟨a⟩ : Nonempty (Query n r ↪ B w) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin]; exact hw.queries)
  have hq := packed_request A hn fa hw hi inp idx rep i hc he keys row hk (fun j => (a j).val)
  have hb := Vector.packed.fetch (fun s j => request A hn N (rep s) (keys s j)) a
    (fun s j => addressSum A hn fa (rep s).1 j (A.countBits (rep s))) hq
    (packed_lengths A hn fa hw hi inp idx rep i hc he)
  exact hb.mono (by omega)

theorem grouping_address (R : A.Report r d)
    (z : Encoded.Bits (A.extraSrc hn N R (Worker.index r) (Pin.src (A.owner hn N R ∘ fa)))
      (A.extraDst hn N R (Worker.index r) (Pin.dst (A.owner hn N R ∘ fa))) (A.extraSize R)) :
    (grouping fa A hn R).channels.address z =
      baseAddress A hn fa R ((records fa h d).key z.1.val) +
        ((records fa h d).index z.1.val * A.extraSize R z.1.val + z.2.val) := by
  let p := grouping fa A hn R
  unfold Channels.address baseAddress request
  rw [addressSum_start, Records.Routing.channels_index, Records.Routing.channels_key]
  change start _ _ + _ = start (p.channels.widthAt (p.fromKey _) (p.toKey _)) _ + _
  rw [p.atSrc, p.atDst]

end OAI.LinearAlgebra.MatrixExponent.Processor
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Processor.Controller

open Classical Diagonal
variable {F : Type} [Field F] [Fintype F] {N l n d r h B : ℕ}
  {P : Format N l d n r h} {M : Bank (Fin n)} {A : Expansion F n h}
  {hn : 2 ≤ n} (C : Controller P A hn M B) {i : Fin n}
  (s : Invocation (P := P) (A := A) (hn := hn) (M := M) (B := B) i)

open PacketKernel

abbrev packetRows (P : Format N l d n r h) (B : ℕ) := templates n r * (B * P.count)
abbrev countWidth (P : Format N l d n r h) (B : ℕ) := Nat.clog 2 (Fintype.card (Packet n r (B * P.count)) + 1)
abbrev FrameSlot (P : Format N l d n r h) (A : Expansion F n h) (B : ℕ) :=
  Spot r × Frame A (packetRows P B) (countWidth P B)

def given (x : LocalBit s → Bool) (c : Class r) :
    Given A (packetRows P B) (countWidth P B) (height A (packetRows P B)) → Bool
  | .inl (j, b, k) => fullBit s x (.inr (((memberIndex A hn s.report.val c j).val, k), b))
  | .inr (.inl (a, j)) => A.countBits s.report.val ((c, a), j)
  | .inr (.inr j) => C.physicalBit s (.inr (.inr c)) j.val

def frames (x : LocalBit s → Bool) (z : FrameSlot P A B) : Bool :=
  let c := PacketKernel.candidate (workerAt s) z.1
  match z.2 with
  | .inl _ => decide (active A hn N s.report.val (workerAt s) z.1)
  | .inr (.inl j) => (modeAt A hn N s.report.val (workerAt s) c).bits j
  | .inr (.inr j) => C.given s x c j

private theorem supplied_given (x : LocalBit s → Bool) (z : Symbols s) (c : Classes s) :
    supplied A hn N s.report.val (workerAt s) (localAssignment s x z) c.val
      (memberIndex A hn s.report.val c.val) (C.given s x c.val) := by
  intro j b k hj
  let p := (((memberIndex A hn s.report.val c.val j).val, k), b)
  have ht : target s (.inr (.inl p)) = s.site := (Worker.index r).eq_symm_apply.mp hj
  exact (assigned_row s x z p (.inr ht)).symm

theorem batch_frames (x : LocalBit s → Bool) :
    batch A i (C.frames s x) =
      ∑ z : Symbols s, if C.streams s z then A.factor (localAssignment s x z) (workerAt s) else 0 := by
  let R := s.report.val
  let u := workerAt s
  let e (c : Classes s) := memberIndex A hn R c.val
  let f (c : Classes s) := C.given s x c.val
  have ha (j) : C.frames s x (j, .inl ()) = true ↔ active A hn N R u j := by
    simp only [frames, decide_eq_true_eq]; rfl
  have hm (c : Classes s) :
      Mode.read (fun j => C.frames s x (PacketKernel.index A hn N R u c, .inr (.inl j))) =
        modeAt A hn N R u c.val := by
    simp only [frames, R, u, candidate_index, Mode.read_bits]
  have hb := batch_eq A hn R u (C.frames s x) ha hm
  have h₁ : batch A i (C.frames s x) = ∏ c, closed A R.1 (modeAt A hn N R u c.val) (f c) := by
    simpa only [frames, R, u, candidate_index, f, s.cut] using hb
  have hs (z : Symbols s) : (∀ c, stream A (modeAt A hn N R u c.val)
      (fun j => f c (.inr (.inr j))) (z c)) ↔ C.streams s z := by
    unfold streams
    apply forall_congr'
    intro c
    unfold stream
    rw [modeAt_share]
    have hlen := (symbol_width A (e c) (z c)).trans (PacketKernel.capacity A (packetRows P B))
    have hmod (j : Fin (A.classWidth R c.val)) : (Fin.ofNat (2 ^ height A (packetRows P B)) j.val).val = j.val :=
      Nat.mod_eq_of_lt (j.isLt.trans_le hlen)
    simp only [f, given, hmod]; rfl
  rw [h₁, product_eq A hn N R u e f (localAssignment s x) (PacketKernel.capacity A _) (fun c z =>
    A.cnt_countBits R (c.val, z)) (assigned_class s x) (C.supplied_given s x)]
  apply Finset.sum_congr rfl
  intro z _
  exact if_congr (hs z) rfl rfl

end OAI.LinearAlgebra.MatrixExponent.Processor.Controller
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Processor.Controller

open Classical Diagonal
variable {F : Type} [Field F] [Fintype F] {N l n d r h B : ℕ}
  {P : Format N l d n r h} {M : Bank (Fin n)} {A : Expansion F n h}
  {hn : 2 ≤ n} (C : Controller P A hn M B) {i : Fin n}
  (s : Invocation (P := P) (A := A) (hn := hn) (M := M) (B := B) i)

def localPins (x : LocalBit s → Bool) : Pin N l l r → Bool := fullBit s x ∘ Sum.inl

def localRows (x : LocalBit s → Bool) : A.Assignment hn N s.report.1
  | .inl p => fullBit s x (.inr p)
  | .inr c => (choice (symbols_exist s)) (.inr (.inr c))

def bankData (x : LocalBit s → Bool) : M.Data → Bool :=
  P.fill M A hn B s.report (localRows s x) (Pin.input C.pad (localPins s x)) (workerAt s) C.index

omit [Fintype F] in
private theorem pin_eq (x : LocalBit s → Bool) (z : Symbols s) (e : Pin N l l r)
    (he : incident s (.inl e)) : extendLocal s x z (.inl e) = localPins s x e := by
  unfold extendLocal localPins
  rw [dite_eq_left he, Function.comp_apply, fullBit_at s x (.inl e) he]
  rfl

private theorem bankData_eq (hw : P.which = (Format.prescribed d h P.count P.colors).which)
    (x : LocalBit s → Bool) (z : Symbols s) :
    P.fill M A hn B s.report (localAssignment s x z)
      (Pin.input C.pad (fun e => extendLocal s x z (.inl e))) (workerAt s) C.index = C.bankData s x := by
  funext j
  unfold bankData Format.fill
  split_ifs with h
  · apply congrArg (fun f => Function.extend (C.index j.1 (Layout.symbol (workerAt s))) f
      (fun _ => false) j.2.2)
    funext k
    split_ifs with hk
    · rw [congrFun hw k.val] at hk
      rcases k with ⟨v|⟨p, b⟩|e|e, hk'⟩
      · rfl
      · apply assigned_row
        left
        exact (Worker.index r).eq_symm_apply.mp hk
      · apply Pin.input_local
        intro q hq
        apply pin_eq
        right
        apply (Worker.index r).eq_symm_apply.mp
        change A.owner hn N s.report.val (P.colors q.position) = workerAt s
        rw [hq]
        exact hk
      · rfl
    · rfl
  · rfl

theorem joint_eq (hw : P.which = (Format.prescribed d h P.count P.colors).which)
    (x : LocalBit s → Bool) (z : Symbols s) :
    C.joint s.report s.script (C.code (some (s.site, s.script))) (workerAt s)
        (fun e => extendLocal s x z (.inl e)) (localAssignment s x z) =
      Pin.mask F (workerAt s) (C.code (some (s.site, s.script))) (localPins s x) *
        (M.result F (Sum.elim (C.bankData s x) s.script) * A.factor (localAssignment s x z) (workerAt s)) := by
  unfold joint
  rw [C.bankData_eq s hw]
  apply congrArg (· * _)
  apply Pin.mask_local _ _ _ _ (P.route A hn B s.report)
  intro e he
  exact pin_eq s x z e (.inl ((Worker.index r).eq_symm_apply.mp he))

end OAI.LinearAlgebra.MatrixExponent.Processor.Controller
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Processor.Controller

open Diagonal Classical OAI.LinearAlgebra.MatrixExponent.Processor.Vector
variable {F : Type} [Field F] [Fintype F] {N l n d r h B w c : ℕ}
  {P : Format N l d n r h} {M : Bank (Fin n)} {A : Expansion F n h}
  {hn : 2 ≤ n} (C : Controller P A hn M B) [LinearOrder (Name n r)]

abbrev channels (R : P.Reports A hn B) := (grouping P.colors A hn R.1).channels

def numberInOrder : Controller P A hn M B :=
  { C with number := fun R => (channels R).serial }

variable {i : Fin n}

variable [NeZero (N / 4)] [NeZero (3 * r)]

def get (w : ℕ) (s : (Invocation (P := P) (A := A) (hn := hn) (M := M) (B := B) i)) (j : Name n r) (k : ℕ) : Bool :=
  let q := request A hn N s.report.1 j
  let x := (baseAddress A hn P.colors s.report.1 j + k) % 2 ^ w
  s.physical (Fin.ofNat (N / 4) (routeAddress N (pairCount s.report) s.site q.1 q.2.1 x % 2 ^ w))

theorem packed_get (hw : Limits A N r (B * P.count) w) (hi : Fintype.card (Machine.Ports N l l) ≤ 2 ^ w)
    (key : (Invocation (P := P) (A := A) (hn := hn) (M := M) (B := B) i) → Coloring.B w → Name n r) (idx : Name n r ↪ Coloring.B w) (k : Vector.Array (Invocation (P := P) (A := A) (hn := hn) (M := M) (B := B) i) w)
    (hp : packed (U := raw _) F C.input (fun s j => (idx (key s j)).val) c)
    (hk : packed (U := raw _) F C.input k c) :
    packed (U := raw _) F C.input (fun s j => (get w s (key s j) (k s j)).toNat) (c + 250) := by
  let rep (s : (Invocation (P := P) (A := A) (hn := hn) (M := M) (B := B) i)) := s.report.1
  have hg := packed_request A hn P.colors hw hi C.input C.countPort rep i Invocation.cut
    C.counts_eq key idx hp
  have hb := packed_base A hn P.colors hw hi C.input C.countPort rep i Invocation.cut
    C.counts_eq key idx hp
  have hh := C.packed_skip hw hi C.input C.countPort (fun s : (Invocation (P := P) (A := A) (hn := hn) (M := M) (B := B) i) => s.report) i Invocation.cut C.counts_eq
  have hu := C.worker_net (i := i) hi ((Nat.le_pow (by decide : 0 < 5)).trans hw.pairs)
  let physical (p : Coloring.B w) : Machine.Ports N l l := .inr (.inr (Fin.ofNat (N / 4) p.val))
  have hread := packed.named F (C.input (i := i)) physical (c := 0) (by simpa using hi)
  have hr := hw.pos
  have hcap := (Nat.pow_le_pow_right (NeZero.pos (3 * r)) (by decide : 2 ≤ 5)).trans hw.pairs
  let q (s : (Invocation (P := P) (A := A) (hn := hn) (M := M) (B := B) i)) (j : Coloring.B w) := request A hn N (rep s) (key s j)
  apply packed.read_channel (N := N) (c := c + 82) (a := fun s j => (q s j).1)
    (b := fun s j => (q s j).2.1) (u := fun s _ => s.site) (by omega) hcap
    (hh.mono (by omega)) (hu.mono (by omega))
    ((hg (fun a => a.1.val)).mono (by omega)) ((hg (fun a => a.2.1.val)).mono (by omega))
    ((hb.add hk).reduce.mono (by omega)) (hread.mono (by omega))
  · intro s u v
    exact (Links.skip_lt_of_load (C.pairSum s.report) C.links u v).trans_le hw.bits
  · exact fun _ _ => Nat.mod_lt _ (pow_pos (by decide) _)

end OAI.LinearAlgebra.MatrixExponent.Processor.Controller
end
end

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Processor.PinIndex

open Diagonal
variable {R N l r n : ℕ}

abbrev Domain (N l r : ℕ) := Fin l ⊕ (Fin (4 * N / r) × Fin (3 * r))

def old : Pin N l l r → ℕ
  | .inl t => t.1.val
  | .inr (.inl _) => 0
  | .inr (.inr t) => t.1.val.1.val

theorem old_lt (q : Pin N l l r) (hr : 0 < 3 * r) : old q < 3 * r := by
  rcases q with q | q | q
  · exact q.1.isLt
  · exact hr
  · exact q.1.val.1.isLt

def physical (p : Fin (N / 4)) (u : Fin R) : Option (Links.Slot R N) :=
  if h : p.val < R * (N / (4 * R)) then
    let z := finProdFinEquiv.symm ⟨p.val, h⟩
    let v := z.1 - u
    if k : u < v then some (⟨(u, v), k⟩, z.2) else none
  else none

theorem physical_address (e : Links.Slot R N) :
    physical (Links.address e) e.1.val.1 = some e := by
  let z := (e.1.val.1 + e.1.val.2, e.2)
  have h : (Links.address e).val < R * (N / (4 * R)) := (finProdFinEquiv z).isLt
  have he : (⟨(Links.address e).val, h⟩ : Fin (R * (N / (4 * R)))) = finProdFinEquiv z := rfl
  let _ : NeZero R := ⟨e.1.val.1.pos.ne'⟩
  simp [physical, h, he, z, e.1.property]

theorem physical_spec {p : Fin (N / 4)} {u : Fin R} {e : Links.Slot R N}
    (h : physical p u = some e) : Links.address e = p ∧ e.1.val.1 = u := by
  let _ : NeZero R := ⟨u.pos.ne'⟩
  unfold physical at h
  split at h <;> try contradiction
  rename_i hp
  let z := finProdFinEquiv.symm (⟨p.val, hp⟩ : Fin (R * (N / (4 * R))))
  dsimp only at h
  split at h <;> try contradiction
  cases Option.some.inj h
  refine ⟨Fin.ext ?_, rfl⟩
  change (finProdFinEquiv (u + (z.1 - u), z.2)).val = p.val
  rw [add_sub_cancel]
  exact congrArg Fin.val (finProdFinEquiv.apply_symm_apply ⟨p.val, hp⟩)

def prior (p : Machine.Ports N l l) (j : Fin (3 * r)) : Option (Pin N l l r) :=
  match p with
  | .inl x => some (.inl (j, x))
  | .inr (.inl x) => if j.val = 0 then some (.inr (.inl x)) else none
  | .inr (.inr x) => (physical x j).map (fun t => .inr (.inr t))

theorem prior_old (q : Pin N l l r) (j : Fin (3 * r)) (h : old q = j.val) :
    prior q.position j = some q := by
  rcases q with ⟨u, v⟩ | q | q
  · rw [← (show u = j from Fin.ext h)]; rfl
  · change 0 = j.val at h
    simp [Pin.position, prior, h.symm]
  · rw [← (show q.1.val.1 = j from Fin.ext h)]
    simp [Pin.position, prior, physical_address]

theorem prior_spec {p : Machine.Ports N l l} {j : Fin (3 * r)} {q : Pin N l l r}
    (h : prior p j = some q) : q.position = p ∧ old q = j.val := by
  rcases p with p | p | p
  · cases Option.some.inj h; exact ⟨rfl, rfl⟩
  · simp only [prior] at h
    split at h <;> try contradiction
    cases Option.some.inj h
    exact ⟨rfl, by symm; assumption⟩
  · obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨hp, hj⟩ := physical_spec he
    simp [Pin.position, old, hp, hj]

variable (fa : Machine.Ports N l l → Label n r) (hfa : ∀ z, multiplicity fa z * r ^ n ≤ 4 * N)
  (i : Fin n) (g : Fin r)

abbrev Selected := {p // fa p i = g}

def portIndex : Selected fa i g ↪ Fin (4 * N / r) :=
  (Fintype.equivFin _).toEmbedding.trans
    (Fin.castLEEmb ((Nat.le_div_iff_mul_le g.pos).mpr (project_bound fa hfa i g)))

def readPort (j : Fin (4 * N / r)) : Option (Machine.Ports N l l) :=
  if h : j.val < Fintype.card (Selected fa i g) then
    some ((Fintype.equivFin (Selected fa i g)).symm ⟨j.val, h⟩).val else none

theorem readPort_index (p : Selected fa i g) :
    readPort fa i g (portIndex fa hfa i g p) = some p.val := by
  have he : (portIndex fa hfa i g p).val = (Fintype.equivFin _ p).val := rfl
  simp [readPort, he]

theorem index_readPort (p : Selected fa i g) (j : Fin (4 * N / r))
    (he : readPort fa i g j = some p.val) : portIndex fa hfa i g p = j := by
  unfold readPort at he
  split at he <;> try contradiction
  rename_i hj
  have h : (Fintype.equivFin (Selected fa i g)).symm ⟨j.val, hj⟩ = p :=
    Subtype.ext (Option.some.inj he)
  apply Fin.ext
  change (Fintype.equivFin _ p).val = j.val
  rw [← h, Equiv.apply_symm_apply]

open Controller Classical
variable {F : Type} [Field F] {d h B : ℕ} {i}
  {P : Format N l d n r h} {M : Bank (Fin n)} {A : Expansion F n h} {hn : 2 ≤ n}
  (hf : ∀ z, multiplicity P.colors z * r ^ n ≤ 4 * N)

variable (s : Invocation (P := P) (A := A) (hn := hn) (M := M) (B := B) i)

abbrev Here := {q : Pin N l l r // incident s (.inl q)}

def own (q : Pin N l l r) := ∃ j, q = .inl (s.site, j)

private theorem here_iff (q : Pin N l l r) :
    incident s (.inl q) ↔ own s q ∨ target s (.inl q) = s.site := by
  rcases q with ⟨u, j⟩ | q
  · simp [incident, own, source, Expansion.extraSrc, Pin.src]
  · simp [incident, own, source, target, Expansion.extraSrc, Expansion.extraDst, Pin.src]

def axis := Layout.axis hn i (workerAt s)
def symbol := Layout.symbol (workerAt s)

theorem selected (q : Pin N l l r) (ht : target s (.inl q) = s.site) :
    P.colors q.position (axis s) = symbol s := by
  have h : A.owner hn N s.report.val (P.colors q.position) = workerAt s :=
    (Worker.index r).eq_symm_apply.mpr ht
  unfold axis symbol
  rw [← h, ← congrArg (Layout.axis (r := r) hn) s.cut]
  unfold Expansion.owner
  split <;> rfl

def cellPort : Domain N l r → Option (Machine.Ports N l l)
  | .inl j => some (.inl j)
  | .inr p => readPort P.colors (axis s) (symbol s) p.1

def cellWorker : Domain N l r → Fin (3 * r)
  | .inl _ => s.site
  | .inr p => p.2

def candidate (e : Domain N l r) : Option (Pin N l l r) :=
  (cellPort s e).bind fun p => prior p (cellWorker s e)

def decode (e : Domain N l r) : Option (Pin N l l r) :=
  (candidate s e).bind (fun q =>
    if e.isLeft ∨ target s (.inl q) = s.site ∧ ¬ own s q then some q else none)

theorem decode_left (j : Fin l) : decode s (.inl j) = some (.inl (s.site, j)) := by
  simp [decode, candidate, cellPort, cellWorker, prior]

theorem decode_right (k : Fin (4 * N / r)) (u : Fin (3 * r)) (q : Pin N l l r) :
    decode s (.inr (k, u)) = some q ↔
      readPort P.colors (axis s) (symbol s) k = some q.position ∧
        old q = u.val ∧ target s (.inl q) = s.site ∧ ¬own s q := by
  unfold decode candidate cellPort cellWorker
  simp only [Sum.isLeft_inr, Bool.false_eq_true, false_or, Option.bind_eq_some_iff]
  constructor
  · rintro ⟨q', ⟨p, hp, hp'⟩, h⟩
    split at h <;> try contradiction
    cases Option.some.inj h
    obtain ⟨rfl, he⟩ := prior_spec hp'
    exact ⟨hp, he, by assumption⟩
  · rintro ⟨hp, he, h⟩
    exact ⟨q, ⟨q.position, hp, prior_old q u he⟩, ite_eq_left h⟩

private def place (q : Here s) : Domain N l r :=
  if h : own s q.val then .inl h.choose else
    .inr (portIndex _ hf _ _ ⟨q.val.position, selected s q.val ((here_iff s _).mp q.2 |>.resolve_left h)⟩,
      ⟨old q.val, old_lt _ s.site.pos⟩)

private theorem decode_place (q : Here s) : decode s (place hf s q) = some q.val := by
  unfold place
  split
  · rename_i h
    exact (decode_left s _).trans (congrArg some h.choose_spec.symm)
  · rename_i h
    exact (decode_right ..).mpr ⟨readPort_index .., rfl, ((here_iff s _).mp q.2).resolve_left h, h⟩

def encode : Here s ↪ Domain N l r :=
  ⟨place hf s, fun x y h => Subtype.ext (Option.some.inj
    ((decode_place hf s x).symm.trans ((congrArg (decode s) h).trans (decode_place hf s y))))⟩

theorem decode_encode (q : Here s) : decode s (encode hf s q) = some q.val := decode_place hf s q

theorem decode_eq (e : Domain N l r) (q : Pin N l l r) :
    decode s e = some q ↔ ∃ hq, encode hf s ⟨q, hq⟩ = e := by
  constructor
  · intro he
    rcases e with j | ⟨k, u⟩
    · rw [decode_left, Option.some.injEq] at he
      have h : own s q := ⟨j, he.symm⟩
      refine ⟨(here_iff s q).mpr (.inl h), ?_⟩
      change place hf s _ = _
      simp only [place, dite_eq_left h, Sum.inl.injEq]
      exact congrArg Prod.snd (Sum.inl.inj (h.choose_spec.symm.trans he.symm))
    · obtain ⟨hp, hu, ht, h⟩ := (decode_right ..).mp he
      refine ⟨.inr ht, ?_⟩
      change place hf s _ = _
      simp only [place, dite_eq_right h, Sum.inr.injEq]
      exact Prod.ext (index_readPort _ hf _ _ _ _ hp) (Fin.ext hu)
  · rintro ⟨hq, rfl⟩
    exact decode_encode hf s ⟨q, hq⟩

end OAI.LinearAlgebra.MatrixExponent.Processor.PinIndex
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Processor.Controller

open Diagonal
variable {F : Type} [Field F] [Fintype F] {N l n d r h B w : ℕ}
  {P : Format N l d n r h} {M : Bank (Fin n)} {A : Expansion F n h}
  {hn : 2 ≤ n} (C : Controller P A hn M B) [LinearOrder (Name n r)]
  {i : Fin n}

noncomputable def key (P : Format N l d n r h) (B : ℕ) (e : Edge P B) : Name n r :=
  (records P.colors h (B * P.count)).key e

noncomputable def offset (P : Format N l d n r h) (B : ℕ) (e : Edge P B) : ℕ :=
  (records P.colors h (B * P.count)).index e

omit [LinearOrder (Name n r)] [Fintype F] in
theorem ends_eq (s : (Invocation (P := P) (A := A) (hn := hn) (M := M) (B := B) i)) (e : Edge P B) :
    request A hn N s.report.val (key P B e) = (source s e, target s e, some (key P B e)) := by
  let t := grouping P.colors A hn s.report.1
  exact Prod.ext (t.atSrc e) (Prod.ext (t.atDst e) rfl)

variable [NeZero (N / 4)]

theorem get_eq (hw : N ≤ 2 ^ w) (s : (Invocation (P := P) (A := A) (hn := hn) (M := M) (B := B) i)) (z : Encoded.Bits (source s) (target s) (width s))
    (he : incident s z.1.val) :
    C.numberInOrder.receive s z he =
      get w s (key P B z.1.val) (offset P B z.1.val * width s z.1.val + z.2.val) := by
  let c := channels s.report
  have hq := C.pairSum s.report
  let v := Links.token _ _ c.serial z z.1.2
  have hv : v.2.val < N :=
    v.2.isLt.trans_le ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)).trans
      ((hq _).trans (Nat.div_le_self ..)))
  have haddr : c.address z < 2 ^ w := by rw [← c.token_address z z.1.2]; exact hv.trans_le hw
  let loc := Links.location _ _ c.serial hq C.links s.site z z.1.2 he
  have hx : loc.val = routeAddress N (pairCount s.report) s.site (source s z.1.val)
      (target s z.1.val) (c.address z) := c.location_eq _ _ _ _ _ _
  unfold get
  rw [ends_eq]
  change s.physical loc = s.physical (Fin.ofNat (N / 4) (routeAddress N (pairCount s.report) s.site
    (source s z.1.val) (target s z.1.val)
    ((baseAddress A hn P.colors s.report.val (key P B z.1.val) +
      (offset P B z.1.val * width s z.1.val + z.2.val)) % 2 ^ w) % 2 ^ w))
  have ha := grouping_address A hn P.colors s.report.val z
  change c.address z = baseAddress A hn P.colors s.report.val (key P B z.1.val) +
    (offset P B z.1.val * width s z.1.val + z.2.val) at ha
  rw [← ha, Nat.mod_eq_of_lt haddr, ← hx, Nat.mod_eq_of_lt (loc.isLt.trans_le ((Nat.div_le_self ..).trans hw))]
  exact congrArg s.physical (Fin.ext (Nat.mod_eq_of_lt loc.isLt).symm)

end OAI.LinearAlgebra.MatrixExponent.Processor.Controller
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Processor.PinIndex

open Controller Diagonal Classical
variable {N l r n : ℕ}

inductive Kind (r : ℕ) where
  | empty
  | literal
  | broadcast
  | link (j : Fin (3 * r))
  deriving DecidableEq, Fintype

theorem card_kind (r : ℕ) : Fintype.card (Kind r) = 3 * r + 3 := by
  let e : Kind r ≃ Option (Option (Option (Fin (3 * r)))) := {
    toFun
      | .empty => none
      | .literal => some none
      | .broadcast => some (some none)
      | .link j => some (some (some j))
    invFun
      | none => .empty
      | some none => .literal
      | some (some none) => .broadcast
      | some (some (some j)) => .link j
    left_inv x := by cases x <;> rfl
    right_inv x := by rcases x with _ | (_ | (_ | _)) <;> rfl
  }
  rw [Fintype.card_congr e]
  simp

def kind : Option (Machine.Ports N l l) → Kind r
  | none => .empty
  | some (.inl _) => .literal
  | some (.inr (.inl _)) => .broadcast
  | some (.inr (.inr p)) =>
    if hp : p.val < 3 * r * (N / (4 * (3 * r))) then .link (finProdFinEquiv.symm ⟨p.val, hp⟩).1
    else .empty

def mode (k : Kind r) (j : Fin (3 * r)) : ℕ :=
  match k with
  | .empty => 0
  | .literal => 1
  | .broadcast => if j.val = 0 then 2 else 0
  | .link a => if j < a - j then 2 else 0

def tag : Option (Pin N l l r) → ℕ
  | none => 0
  | some (.inl _) => 1
  | some (.inr _) => 2

theorem mode_spec (p : Option (Machine.Ports N l l)) (j : Fin (3 * r)) :
    mode (kind p) j = tag (p.bind fun t => prior t j) := by
  rcases p with _ | (x|x|x)
  · rfl
  · rfl
  · simp only [kind, mode, Option.bind_some, prior]
    split <;> rfl
  · simp only [kind, Option.bind_some, prior, physical]
    split
    · unfold mode
      dsimp only
      split <;> rfl
    · rfl

variable {F : Type} [Field F] {d h B w : ℕ} {i : Fin n}
  {P : Format N l d n r h} {M : Bank (Fin n)} {A : Expansion F n h} {hn : 2 ≤ n}
  (s : Invocation (P := P) (A := A) (hn := hn) (M := M) (B := B) i)

def shared (e : Domain N l r) := (decode s e).any (fun q => decide (source s (.inl q) ≠ target s (.inl q)))

def label [NeZero r] (fa : Machine.Ports N l l → Label n r) (p : Option (Machine.Ports N l l)) :=
  (p.map fa).getD (fun _ => 0)

def query [NeZero r] (e : Domain N l r) : Name n r :=
  .inl (.inl (cellWorker s e, label P.colors (cellPort s e)))

def placeInClass (fa : Machine.Ports N l l → Label n r) : Option (Machine.Ports N l l) → ℕ
  | some (.inl j) => (Records.partition (fun t => fa (.inl t))).index j
  | _ => 0

def state (u a b : Fin (3 * r)) : ℕ := if u = b then (if u = a then 1 else 2) else 0

def status [NeZero r] (e : Domain N l r) :=
  let k := request A hn N s.report.val (query s e)
  state s.site k.1 k.2.1

private theorem occupied {e : Domain N l r} {q : Pin N l l r} (he : candidate s e = some q) :
    cellPort s e = some q.position ∧ (cellWorker s e).val = old q := by
  obtain ⟨p, hp, hp'⟩ := Option.bind_eq_some_iff.mp he
  obtain ⟨rfl, ho⟩ := prior_spec hp'
  exact ⟨hp, ho.symm⟩

variable [NeZero r]

private theorem literal_key {e : Domain N l r} {u : Fin (3 * r)} {j : Fin l}
    (he : candidate s e = some (.inl (u, j))) :
    query s e = key P B (.inl (.inl (u, j))) ∧
      placeInClass P.colors (cellPort s e) = offset P B (.inl (.inl (u, j))) := by
  obtain ⟨hp, ho⟩ := occupied s he
  rw [query, hp, show cellWorker s e = u from Fin.ext ho]
  exact ⟨rfl, rfl⟩

private theorem status_eq {e : Domain N l r} {q : Pin N l l r} (he : candidate s e = some q) :
    status s e = state s.site (cellWorker s e) (target s (.inl q)) := by
  unfold status query
  rw [(occupied s he).1]
  change state _ ((Worker.index r) ((Worker.index r).symm _)) _ = _
  rw [Equiv.apply_symm_apply]
  rfl

def mark (e : Domain N l r) :=
  if e.isLeft then 3 else mode (kind (cellPort s e)) (cellWorker s e)

def activity (mark status : ℕ) : ℕ :=
  if mark = 3 then (if status = 0 then 2 else 1) else
  if mark = 2 then (if status = 0 then 0 else 1) else
  if mark = 1 ∧ status = 2 then 2 else 0

omit [NeZero r] in
private theorem literal_src (u : Fin (3 * r)) (j : Fin l) :
    source s (.inl (.inl (u, j))) = u := (Worker.index r).apply_symm_apply u

theorem activity_eq (e : Domain N l r) :
    activity (mark s e) (status s e) =
      if (decode s e).isSome then if shared s e then 2 else 1 else 0 := by
  unfold mark
  rw [mode_spec]
  change activity (if e.isLeft then 3 else tag (candidate s e)) _ = _
  unfold shared
  cases e with
  | inl j =>
    have h : candidate s (.inl j) = some (.inl (s.site, j)) := rfl
    rw [decode_left, status_eq s h]
    simp [cellWorker, activity, literal_src, state]
  | inr t =>
    cases h : candidate s (.inr t) with
    | none => simp [decode, h, activity, tag]
    | some q =>
      rw [status_eq s h]
      rcases q with ⟨u, j⟩ | q
      · have he : cellWorker s (.inr t) = u := Fin.ext (occupied s h).2
        rw [he]
        by_cases hh : target s (.inl (.inl (u, j))) = s.site ∧ ¬own s (.inl (u, j))
        · simp only [decode, h, Option.bind_some, Sum.isLeft_inr, Bool.false_eq_true, false_or,
            ite_eq_left hh, Option.any_some, literal_src]
          simp [own] at hh
          simp [tag, activity, state, hh.1, hh.2, Ne.symm hh.2]
        · simp only [decode, h, Option.bind_some, Sum.isLeft_inr, Bool.false_eq_true, false_or,
            ite_eq_right hh]
          simp [own] at hh
          simp [tag, activity, state]
          grind
      · have he : source s (.inl (.inr q)) = target s (.inl (.inr q)) := rfl
        simp [decode, h, tag, activity, own, state]
        grind

variable [Fintype F] [LinearOrder (Name n r)] (C : Controller P A hn M B)

def expected (C : Controller P A hn M B)
    (s : Invocation (P := P) (A := A) (hn := hn) (M := M) (B := B) i) (e : Domain N l r) := (decode s e).any fun q => C.numberInOrder.physicalBit s (.inl q) 0

theorem expected_eq [NeZero (N / 4)] (hw : N ≤ 2 ^ w) (e : Domain N l r) :
    expected C s e =
      if shared s e then get w s (query s e) (placeInClass P.colors (cellPort s e)) else false := by
  unfold expected shared
  cases he : decode s e with
  | none => rfl
  | some q =>
    obtain ⟨q', hc, hc'⟩ := Option.bind_eq_some_iff.mp he
    split at hc' <;> try contradiction
    cases Option.some.inj hc'
    have hi : incident s (.inl q) := by
      rcases e with j | ⟨k, u⟩
      · rw [decode_left, Option.some.injEq] at he
        rw [← he]
        exact .inl (literal_src ..)
      · exact .inr ((decode_right ..).mp he).2.2.1
    by_cases hne : source s (.inl q) ≠ target s (.inl q)
    · rcases q with ⟨u, j⟩ | q
      · obtain ⟨hk, ho⟩ := literal_key s hc
        simp only [Option.any_some, decide_eq_true_eq, ite_eq_left hne, hk, ho]
        have h : width s (.inl (.inl (u, j))) = 1 := rfl
        unfold physicalBit
        rw [dite_eq_left ⟨hne, hi, by omega⟩, C.get_eq hw]
        simp only [h, mul_one, add_zero]
      · exact (hne rfl).elim
    · simp [physicalBit, hne]

end OAI.LinearAlgebra.MatrixExponent.Processor.PinIndex
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Processor.Controller
open Diagonal Classical OAI.LinearAlgebra.MatrixExponent.Processor.Vector
variable {F : Type} [Field F] [Fintype F] {N l d B n r h w : ℕ}
  {A : Expansion F n h} {hn : 2 ≤ n} {P : Format N l d n r h} {M : Bank (Fin n)}
  (C : Controller P A hn M B) {i : Fin n} (hw : Limits A N r (B * P.count) w)
  (hi : Fintype.card (Machine.Ports N l l) ≤ 2 ^ w)

include hi hw in
theorem workerTable {J : Type} [Fintype J] (col : Coloring.B w → J)
    (hc : 3 * r * Fintype.card J ≤ 2 ^ w) (f : Fin (3 * r) → J → ℕ) :
    packed (U := raw _) F (C.input (i := i)) (fun s j => f s.site (col j)) 37 := by
  have : Nonempty J := ⟨col 0⟩
  have : Nonempty (Fin (3 * r)) := ⟨⟨0, Nat.mul_pos (by decide) hw.pos⟩⟩
  let a : Fin (3 * r) ≃ Fin (Fintype.card (Fin (3 * r))) := finCongr (Fintype.card_fin _).symm
  let b := Fintype.equivFin J
  have ht := packed.const (U := raw _) F (C.input (i := i)) (fun j => (b (col j)).val)
    (m := 0) (by rw [pow_zero, mul_one]; exact hi)
  have hu := C.worker_net (i := i) hi ((Nat.le_pow (by decide : 0 < 5)).trans hw.pairs)
  exact packed.named_table (U := raw _) (inp := C.input (i := i)) (c := 5) (d := 0 + 2) f (by rwa [Fintype.card_fin]) (fun s (_ : Coloring.B w) => s.site) (fun _ j => col j)
    a b hu ht

theorem packed_pair [LinearOrder (Name n r)] {c : ℕ} (hw : Limits A N r (B * P.count) w)
    (hi : Fintype.card (Machine.Ports N l l) ≤ 2 ^ w)
    (key : (Invocation (P := P) (A := A) (hn := hn) (M := M) (B := B) i) → Coloring.B w → Name n r) (idx : Name n r ↪ Coloring.B w)
    (hk : packed (U := raw _) F C.input (fun s j => (idx (key s j)).val) c)
    (f : Fin (3 * r) → Fin (3 * r) → Fin (3 * r) → ℕ) :
    packed (U := raw _) F C.input (fun s j =>
      let e := request A hn N s.report.val (key s j)
      f s.site e.1 e.2.1) (c + 92) := by
  have hr : 0 < 3 * r := Nat.mul_pos (by decide) hw.pos
  let _ : NeZero (3 * r) := ⟨Nat.ne_of_gt hr⟩
  let fwd : Query n r → Fin ((3 * r) * (3 * r)) := fun e => finProdFinEquiv (e.1, e.2.1)
  have hp := packed_request A hn P.colors hw hi C.input C.countPort (fun s : (Invocation (P := P) (A := A) (hn := hn) (M := M) (B := B) i) => s.report.val) i
    Invocation.cut C.counts_eq key idx hk (fun j => (fwd j).val)
  have hu := C.worker_net (i := i) hi ((Nat.le_pow (by decide : 0 < 5)).trans hw.pairs)
  have hcap : 3 * r * ((3 * r) * (3 * r)) ≤ 2 ^ w := by
    rw [show 3 * r * ((3 * r) * (3 * r)) = (3 * r) ^ 3 by ring]
    exact (Nat.pow_le_pow_right hr (by decide : 3 ≤ 5)).trans hw.pairs
  let k (u v : ℕ) :=
    let p := finProdFinEquiv.symm (Fin.ofNat ((3 * r) * (3 * r)) v)
    f (Fin.ofNat (3 * r) u) p.1 p.2
  have H := packed.binary k hcap hu hp (fun _ _ => Fin.isLt _) (fun _ _ => Fin.isLt _)
  convert H.mono (n := c + 92) (by omega) using 1
  funext s j
  have e {a : ℕ} [NeZero a] (v : Fin a) : Fin.ofNat a v.val = v := Fin.ext (Nat.mod_eq_of_lt v.isLt)
  simp only [k, e, fwd, Equiv.symm_apply_apply]

end OAI.LinearAlgebra.MatrixExponent.Processor.Controller
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Processor.PinIndex

open Controller Diagonal Classical OAI.LinearAlgebra.MatrixExponent.Processor.Vector
variable {F : Type} [Field F] [Fintype F] {N l d B n r h w : ℕ}
  {A : Expansion F n h} {hn : 2 ≤ n} {P : Format N l d n r h} {M : Bank (Fin n)}
  (C : Controller P A hn M B) {i : Fin n} (hw : Limits A N r (B * P.count) w)
  (hi : Fintype.card (Machine.Ports N l l) ≤ 2 ^ w) (hb : 100 * N ≤ 2 ^ w)
  (cell : Coloring.B w → Domain N l r)

include hw hi in
private theorem left {f g : Vector.Array (Invocation (P := P) (A := A) (hn := hn) (M := M) (B := B) i) w} {a b : ℕ}
    (hf : packed (U := raw _) F C.input f a) (hg : packed (U := raw _) F C.input g b) :
    packed (U := raw _) F C.input (fun s j => if (cell j).isLeft then f s j else g s j)
      (max a b + 26) := by
  have ht := packed.const (U := raw _) F (C.input (i := i))
    (fun j => if (cell j).isLeft then 0 else 1) (m := 0) (w := w) (by rw [pow_zero, mul_one]; exact hi)
  have hz := packed.const (U := raw _) F (C.input (i := i)) (fun _ => 0) (m := 0) (w := w) (by rw [pow_zero, mul_one]; exact hi)
  have h2 : 1 < 2 ^ w := Nat.one_lt_pow (by have := hw.large; omega) (by decide)
  have h := ht.choose_eq hz hf hg (by intro s j; dsimp; split <;> omega) (fun _ _ => Nat.two_pow_pos w)
  convert h.mono (n := max a b + 26) (by omega) using 1
  funext s j
  cases (cell j).isLeft <;> rfl

include hw hi hb in

theorem packed_port (f : Option (Machine.Ports N l l) → ℕ) :
    packed (U := raw _) F C.input (fun (s : (Invocation (P := P) (A := A) (hn := hn) (M := M) (B := B) i)) j => f (cellPort s (cell j))) 64 := by
  let col : Coloring.B w → Option (Fin (4 * N / r)) := fun j =>
    Sum.elim (fun _ => none) (fun p => some p.1) (cell j)
  have hsize : 3 * r * Fintype.card (Option (Fin (4 * N / r))) ≤ 2 ^ w := by
    rw [Fintype.card_option, Fintype.card_fin]
    have hg := Nat.mul_div_le (4 * N) r
    have hr : 3 * r ≤ (3 * r) ^ 2 := Nat.le_pow (by decide)
    have := C.links
    nlinarith
  let v (u : Fin (3 * r)) (k : Option (Fin (4 * N / r))) :=
    let a := (Worker.index r).symm u
    f (k.bind (readPort P.colors (Layout.axis hn i a) (Layout.symbol a)))
  have hp := C.workerTable (i := i) hw hi col hsize v
  have hl := packed.const (U := raw _) F (C.input (i := i))
    (fun j => Sum.elim (fun x => f (some (.inl x))) (fun _ => 0) (cell j))
    (m := 0) (w := w) (by rw [pow_zero, mul_one]; exact hi)
  convert (left C hw hi cell hl hp).mono (n := 64) (by decide) using 1
  funext s j
  unfold col
  cases cell j <;> rfl

include hw hi in
theorem packed_worker :
    packed (U := raw _) F C.input (fun (s : (Invocation (P := P) (A := A) (hn := hn) (M := M) (B := B) i)) j => (cellWorker s (cell j)).val) 31 := by
  have hp := C.worker_net (i := i) hi ((Nat.le_pow (by decide : 0 < 5)).trans hw.pairs)
  have h := packed.const (U := raw _) F (C.input (i := i))
    (fun j => Sum.elim (fun _ => 0) (fun p => p.2.val) (cell j)) (m := 0) (w := w) (by rw [pow_zero, mul_one]; exact hi)
  convert (left C hw hi cell hp h).mono (n := 31) (by decide) using 1
  funext s j
  cases cell j <;> rfl

include hw hi hb in
private theorem packed_table {T : Type} [Fintype T] [Nonempty T]
    (hsize : Fintype.card T * (3 * r) ≤ 2 ^ w)
    (f : Option (Machine.Ports N l l) → T) (g : T → Fin (3 * r) → ℕ) :
    packed (U := raw _) F C.input
      (fun (s : (Invocation (P := P) (A := A) (hn := hn) (M := M) (B := B) i)) j => g (f (cellPort s (cell j))) (cellWorker s (cell j))) 96 := by
  let _ : Nonempty (Fin (3 * r)) := ⟨⟨0, by have := hw.pos; omega⟩⟩
  let e := Fintype.equivFin T
  let v : Fin (3 * r) ≃ Fin (Fintype.card (Fin (3 * r))) := finCongr (Fintype.card_fin _).symm
  have hv := packed_worker (i := i) C hw hi cell
  have hp := packed_port (i := i) C hw hi hb cell (fun k => (e (f k)).val)
  have ht := packed.named_table g (by rwa [Fintype.card_fin])
    (fun (s : (Invocation (P := P) (A := A) (hn := hn) (M := M) (B := B) i)) j => f (cellPort s (cell j))) (fun s j => cellWorker s (cell j)) e v hp hv
  exact ht.mono (by decide)

include hw hi hb in
theorem packed_query [NeZero r] (idx : Name n r ↪ Coloring.B w) :
    packed (U := raw _) F C.input (fun (s : (Invocation (P := P) (A := A) (hn := hn) (M := M) (B := B) i)) j => (idx (query s (cell j))).val) 96 := by
  have hcap : Fintype.card (Label n r) * (3 * r) ≤ 2 ^ w := by
    have := Fintype.card_le_of_injective idx idx.injective
    rw [name_card, Fintype.card_fin] at this
    rw [show Fintype.card (Label n r) = r ^ n by simp [Label], mul_comm]
    omega
  exact packed_table C hw hi hb cell hcap (label P.colors) (fun z u => (idx (.inl (.inl (u, z)))).val)

include hw hi hb in
theorem packed_kind (f : Kind r → Fin (3 * r) → ℕ) :
    packed (U := raw _) F C.input
      (fun (s : (Invocation (P := P) (A := A) (hn := hn) (M := M) (B := B) i)) j => f (kind (cellPort s (cell j))) (cellWorker s (cell j))) 96 := by
  let _ : Nonempty (Kind r) := ⟨.empty⟩
  have hcap : Fintype.card (Kind r) * (3 * r) ≤ 2 ^ w := by
    rw [card_kind]
    have := C.links
    have := hw.pos
    nlinarith
  exact packed_table C hw hi hb cell hcap kind f

include hw hi hb in
theorem packed_mark :
    packed (U := raw _) F C.input (fun (s : (Invocation (P := P) (A := A) (hn := hn) (M := M) (B := B) i)) j => mark s (cell j)) 122 := by
  have hm := packed_kind (i := i) C hw hi hb cell mode
  have h := packed.const (U := raw _) F (C.input (i := i)) (fun _ => 3) (m := 0) (w := w) (by rw [pow_zero, mul_one]; exact hi)
  exact (left C hw hi cell h hm).mono (by decide)

end OAI.LinearAlgebra.MatrixExponent.Processor.PinIndex
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Processor.Controller
open Classical Diagonal OAI.LinearAlgebra.MatrixExponent.Processor.Vector
variable {F : Type} [Field F] [Fintype F] {N l n d r h B w : ℕ}
  {P : Format N l d n r h} {M : Bank (Fin n)} {A : Expansion F n h}
  {hn : 2 ≤ n} (C : Controller P A hn M B) {i : Fin n}

def chosen (s : (Invocation (P := P) (A := A) (hn := hn) (M := M) (B := B) i)) (c : PacketKernel.Spot r) := PacketKernel.candidate (workerAt s) c

omit [Fintype F] in
theorem spot_fit (hw : Limits A N r (B * P.count) w) :
    3 * r * Fintype.card (PacketKernel.Spot r) ≤ 2 ^ w := by
  have : 0 < 3 * r := Nat.mul_pos (by decide) hw.pos
  rw [PacketKernel.card_spot]
  calc
    _ ≤ (3 * r) ^ 3 := by ring_nf; omega
    _ ≤ _ := (Nat.pow_le_pow_right this (by decide)).trans hw.pairs

variable [LinearOrder (Name n r)] (hw : Limits A N r (B * P.count) w)
  (hi : Fintype.card (Machine.Ports N l l) ≤ 2 ^ w)
  (idx : Name n r ↪ Coloring.B w) (a : Coloring.B w → PacketKernel.Spot r)

omit [LinearOrder (Name n r)] in
include hi hw in
theorem packed_chosen :
    packed (U := raw _) F (C.input (i := i))
      (fun s j => (idx (.inr (.inr (chosen s (a j))))).val) 37 :=
  C.workerTable hw hi a (spot_fit hw) (fun u c =>
    (idx (.inr (.inr (PacketKernel.candidate ((Worker.index r).symm u) c)))).val)

include hw hi idx in
theorem packed_class_pair (k : Worker r → Worker r → Worker r → ℕ) :
    packed (U := raw _) F (C.input (i := i)) (fun s j =>
      k (workerAt s) (A.src hn N s.report.1 (.inr (chosen s (a j))))
        (A.dst hn N s.report.1 (.inr (chosen s (a j))))) 129 := by
  let f (s : (Invocation (P := P) (A := A) (hn := hn) (M := M) (B := B) i)) (j : Coloring.B w) : Name n r := .inr (.inr (chosen s (a j)))
  have H := C.packed_pair hw hi f idx (C.packed_chosen hw hi idx a)
    (fun u x y => k ((Worker.index r).symm u) ((Worker.index r).symm x) ((Worker.index r).symm y))
  simpa only [f, request, descriptor, Equiv.symm_apply_apply] using H

include hw hi idx in
theorem packed_enabled :
    packed (U := raw _) F (C.input (i := i)) (fun s j =>
      (decide (PacketKernel.active A hn N s.report.1 (workerAt s) (a j))).toNat) 150 := by
  have h₁ := C.packed_class_pair (i := i) hw hi idx a (fun u x y => if x = u ∨ y = u then 1 else 0)
  have h₂ := C.workerTable (i := i) hw hi a (spot_fit hw) (fun u j =>
    let v := (Worker.index r).symm u
    if PacketKernel.locate v (PacketKernel.candidate v j) = j then 1 else 0)
  have hz := packed.const (U := raw _) F (C.input (i := i)) (fun _ : Coloring.B w => 0)
    (m := 0) (by rw [pow_zero, mul_one]; exact hi)
  have hpow : 1 < 2 ^ w := Nat.one_lt_pow (by have := hw.large; omega) (by decide)
  have hk := hz.select h₁ h₂ hz (fun _ _ => by positivity) (fun _ _ => by split <;> omega)
  convert hk.mono (n := 150) (by decide) using 1
  funext s j
  simp only [PacketKernel.active, chosen, workerAt]
  split_ifs <;> simp_all [Bool.toNat]

private def fromEnds (u x y : Worker r) : PacketKernel.Mode :=
  match x with
  | .home _ => if x = y then .both else .side (decide (y = u))
  | _ => .joint

omit [Fintype F] [LinearOrder (Name n r)] in
private theorem mode_ends (s : (Invocation (P := P) (A := A) (hn := hn) (M := M) (B := B) i)) (c : Class r) :
    PacketKernel.modeAt A hn N s.report.1 (workerAt s) c =
      fromEnds (workerAt s) (A.src hn N s.report.1 (.inr c)) (A.dst hn N s.report.1 (.inr c)) := by
  let u := workerAt s
  let x := A.src hn N s.report.1 (.inr c)
  let y := A.dst hn N s.report.1 (.inr c)
  change (if A.shared N s.report.1 c then if x = y then PacketKernel.Mode.both
    else .side (decide (y = u)) else .joint) = fromEnds u x y
  unfold x
  cases hh : A.shared N s.report.1 c <;> simp [fromEnds, Expansion.src, hh]

include hw hi idx in
theorem packed_mode (b : Coloring.B w → Fin 2) :
    packed (U := raw _) F (C.input (i := i)) (fun s j =>
      ((PacketKernel.modeAt A hn N s.report.1 (workerAt s) (chosen s (a j))).bits (b j)).toNat) 150 := by
  have H (v : Fin 2) := C.packed_class_pair (i := i) hw hi idx a
    (fun u x y => ((fromEnds u x y).bits v).toNat)
  have h := packed.const (U := raw _) F (C.input (i := i)) (fun j => (b j).val)
    (m := 0) (by rw [pow_zero, mul_one]; exact hi)
  have ho := packed.const (U := raw _) F (C.input (i := i)) (fun _ : Coloring.B w => 1)
    (m := 0) (by rw [pow_zero, mul_one]; exact hi)
  have hpow : 1 < 2 ^ w := Nat.one_lt_pow (by have := hw.large; omega) (by decide)
  have hk := h.select ho (H 0) (H 1) (fun _ j => (b j).isLt.trans_le hpow) (fun _ _ => hpow)
  convert hk.mono (n := 150) (by decide) using 1
  funext s j
  rw [mode_ends]
  generalize b j = k
  fin_cases k <;> rfl

end OAI.LinearAlgebra.MatrixExponent.Processor.Controller
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Processor.Controller
open Classical Diagonal OAI.LinearAlgebra.MatrixExponent.Processor.Vector
variable {F : Type} [Field F] [Fintype F] {N l n d r h B w : ℕ}
  {P : Format N l d n r h} {M : Bank (Fin n)} {A : Expansion F n h}
  {hn : 2 ≤ n} (C : Controller P A hn M B) {i : Fin n}

private theorem class_card : Fintype.card (Class r) = r ^ 3 := by simp [Class]; ring

variable (hw : Limits A N r (B * P.count) w) (hi : Fintype.card (Machine.Ports N l l) ≤ 2 ^ w)
  (a : Coloring.B w → PacketKernel.Spot r)

include hw hi in
theorem packed_counts_frame (hc : 9 * Fintype.card (A.CountBit r (B * P.count)) ≤ 2 ^ w)
    (b : Coloring.B w → A.I × Fin (countWidth P B)) :
    packed (U := raw _) F (C.input (i := i)) (fun s j =>
      (A.countBits s.report.val ((chosen s (a j), (b j).1), (b j).2)).toNat) 47 := by
  let D := A.CountBit r (B * P.count)
  let J := PacketKernel.Spot r × A.I × Fin (countWidth P B)
  let f (u : Fin (3 * r)) (z : J) : D :=
    ((PacketKernel.candidate ((Worker.index r).symm u) z.1, z.2.1), z.2.2)
  have cap : 3 * r * Fintype.card J ≤ 2 ^ w := by
    calc
      _ = 9 * Fintype.card D := by
        simp only [J, D, Expansion.CountBit, PacketKernel.Spot, Class, Fintype.card_prod, Fintype.card_fin, countWidth]
        ring
      _ ≤ _ := hc
  have : Nonempty D := ⟨f ⟨0, by have := hw.pos; omega⟩ (a 0, b 0)⟩
  obtain ⟨e⟩ : Nonempty (D ↪ Coloring.B w) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin]; exact hw.counts)
  have hk := C.workerTable (i := i) hw hi (fun j => (a j, b j)) cap (fun u j => (e (f u j)).val)
  have ht (j : Coloring.B w → D) : packed (U := raw _) F (C.input (i := i))
      (fun s k => (A.countBits s.report.val (j k)).toNat) 2 := by
    have h := packed.named F (C.input (i := i)) (C.countPort ∘ j) (c := 0) (by simpa using hi)
    convert h using 1
    funext s k
    exact congrArg Bool.toNat (congrFun (C.counts_eq s) (j k)).symm
  have H := packed.fetch (fun (s : (Invocation (P := P) (A := A) (hn := hn) (M := M) (B := B) i)) j => f s.site (a j, b j)) e
    (fun s k => (A.countBits s.report.val k).toNat) hk ht
  exact H.mono (by decide)

include hw hi in
private theorem packed_all_widths (j : Coloring.B w → Class r) :
    packed (U := raw _) F (C.input (i := i)) (fun s k => A.classWidth s.report.val (j k)) 7 := by
  let v := countWidth P B
  let f := A.chargeBits i
  have hb := Install.BNet.copies (linear_register F f w v) (Class r)
  let addr : Class r × (A.I × Fin v) → Machine.Ports N l l :=
    fun p => C.countPort ((p.1, p.2.1), p.2.2)
  have h := hb.pull addr
  apply packed.reshape _ j h
  · have h₁ : Fintype.card (Class r) ≤ 2 ^ w := by
      rw [class_card]
      exact (Nat.pow_le_pow_right hw.pos (by omega)).trans hw.power
    have h₂ : Fintype.card (Class r) * (Fintype.card A.I * v) ≤ 2 ^ w := by
      simpa only [v, countWidth, Expansion.CountBit, Fintype.card_prod, Fintype.card_fin, mul_assoc] using hw.counts
    rw [Fintype.card_prod (Class r) (A.I × Fin v), Fintype.card_prod A.I (Fin v), Fintype.card_fin]
    have h₃ : Fintype.card (Class r) * (20000 * (1 + Fintype.card A.I * v) * (1 + w)) ≤
        40000 * 2 ^ w * (1 + w) := by
      have hh := Nat.mul_le_mul_right (20000 * (1 + w)) (Nat.add_le_add h₁ h₂)
      nlinarith only [hh]
    have h₄ : 50000 * (1 + w) ≤ (100 + w) ^ 7 := by ring_nf; omega
    nlinarith only [h₂, h₃, hi, Nat.mul_le_mul_right w h₁, Nat.mul_le_mul_left (2 ^ w) h₄]
  · intro s k t
    change digits w (linear f (fun y => C.input s (addr (j k, y)))) t = _
    have hh (z : A.I) : Processor.number (fun y => C.input s (addr (j k, (z, y)))) =
        (s.report.val.2 (j k, z)).val := by
      change Processor.number (fun y => (C.input s ∘ C.countPort) ((j k, z), y)) = _
      rw [C.counts_eq s]
      exact A.cnt_countBits _ _
    simp only [linear, hh, Expansion.classWidth, f, Expansion.chargeBits, s.cut]

include hw hi in
theorem packed_frame_width :
    packed (U := raw _) F (C.input (i := i))
      (fun s j => A.classWidth s.report.val (chosen s (a j))) 47 := by
  have : Nonempty (Fin r) := ⟨⟨0, hw.pos⟩⟩
  obtain ⟨idx⟩ : Nonempty (Class r ↪ Coloring.B w) := Function.Embedding.nonempty_of_card_le
    (by rw [class_card, Fintype.card_fin]; exact (Nat.pow_le_pow_right hw.pos (by omega)).trans hw.power)
  have hk := C.workerTable (i := i) hw hi a (spot_fit hw)
    (fun u c => (idx (PacketKernel.candidate ((Worker.index r).symm u) c)).val)
  have H := packed.fetch (fun (s : (Invocation (P := P) (A := A) (hn := hn) (M := M) (B := B) i)) j => chosen s (a j)) idx
    (fun s c => A.classWidth s.report.1 c) hk (C.packed_all_widths hw hi)
  exact H.mono (by decide)

end OAI.LinearAlgebra.MatrixExponent.Processor.Controller
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Processor.Controller
open Classical Diagonal OAI.LinearAlgebra.MatrixExponent.Processor.Vector
variable {F : Type} [Field F] [Fintype F] {N l d B n r h w c : ℕ}
  {A : Expansion F n h} {hn : 2 ≤ n} {P : Format N l d n r h} {M : Bank (Fin n)}
  (C : Controller P A hn M B) {i : Fin n}

theorem packed_workerLookup (hw : Limits A N r (B * P.count) w)
    (hi : Fintype.card (Machine.Ports N l l) ≤ 2 ^ w)
    {J : Type} [Fintype J] [Nonempty J] (hc : 3 * r * Fintype.card J ≤ 2 ^ w)
    (col : (Invocation (P := P) (A := A) (hn := hn) (M := M) (B := B) i) → Coloring.B w → J) (idx : J ↪ Coloring.B w)
    (hk : packed (U := raw _) F C.input (fun s j => (idx (col s j)).val) c)
    (f : Worker r → J → ℕ) :
    packed (U := raw _) F C.input (fun s j => f (workerAt s) (col s j)) (c + 44) := by
  have : Nonempty (Fin (3 * r)) := ⟨⟨0, Nat.mul_pos (by decide) hw.pos⟩⟩
  let a : Fin (3 * r) ≃ Fin (Fintype.card (Fin (3 * r))) := finCongr (Fintype.card_fin _).symm
  let b := Fintype.equivFin J
  have hu := C.worker_net (i := i) hi ((Nat.le_pow (by decide : 0 < 5)).trans hw.pairs)
  have hslot := packed.remap col idx hk (fun j => (b j).val)
  have hv := packed.named_table (U := raw _) (inp := C.input (i := i))
    (c := 5) (d := c + 12) (fun u j => f ((Worker.index r).symm u) j)
    (by rwa [Fintype.card_fin]) (fun s (_ : Coloring.B w) => s.site) col a b hu hslot
  exact hv.mono (by omega)

end OAI.LinearAlgebra.MatrixExponent.Processor.Controller
end
end

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Processor.SlotKey

open Diagonal Controller
variable {F : Type} [Field F] {N l d B n r h : ℕ}
  {P : Format N l d n r h} {A : Expansion F n h} {M : Bank (Fin n)} {hn : 2 ≤ n} {i : Fin n}

abbrev Domain (n r t h : ℕ) := Fin (count n r) × Fin t × Fin h

def expand (hn : 2 ≤ n) (i : Fin n) (u : Worker r) {t : ℕ} (x : Domain n r t h) :=
  atRow (enumerate hn i u x.1).val x.2.1 x.2.2

theorem expand_injective (hn : 2 ≤ n) (i : Fin n) (u : Worker r) {t : ℕ} :
    Function.Injective (expand (h := h) hn i u (t := t)) := by
  intro a b he
  have hk := congrArg SlotKey.key he
  have ha := congrArg (fun p => (p.1.1.2, p.1.2.2)) he
  exact Prod.ext ((enumerate hn i u).injective (Subtype.ext hk)) ha

variable (s : Invocation (P := P) (A := A) (hn := hn) (M := M) (B := B) i)

abbrev Here := {q : Position n r (B * P.count) h × Bool // incident s (.inr (.inl q))}

private theorem seen (q : Here s) :
    focus hn i (workerAt s) (SlotKey.key q.1) = Layout.symbol (workerAt s) := by
  have hq : A.src hn N s.report.1 (.inl q.val) = workerAt s ∨
      A.dst hn N s.report.1 (.inl q.val) = workerAt s :=
    q.2.imp (Worker.index r).eq_symm_apply.mpr (Worker.index r).eq_symm_apply.mpr
  rcases hq with hq | hq
  · simpa only [s.cut, hq] using visible_src hn A N s.report.1 q.val
  · simpa only [s.cut, hq] using visible_dst hn A N s.report.1 q.val

private def shrink (q : Here s) : Domain n r (B * P.count) h :=
  ((enumerate hn i (workerAt s)).symm ⟨SlotKey.key q.val, seen s q⟩, q.val.1.1.2, q.val.1.2.2)

private theorem expand_shrink (q : Here s) : expand hn i (workerAt s) (shrink s q) = q := by
  simp only [expand, shrink, Equiv.apply_symm_apply]
  rfl

def encode : Here s ↪ Domain n r (B * P.count) h :=
  ⟨shrink s, fun a b h => Subtype.ext ((expand_shrink s a).symm.trans
    ((congrArg (expand hn i (workerAt s)) h).trans (expand_shrink s b)))⟩

theorem expand_encode (q : Here s) : expand hn i (workerAt s) (encode s q) = q := expand_shrink s q

theorem range_encode (x : Domain n r (B * P.count) h) :
    (∃ q, encode s q = x) ↔ incident s (.inr (.inl (expand hn i (workerAt s) x))) := by
  constructor
  · rintro ⟨q, rfl⟩
    rw [expand_encode]
    exact q.property
  · intro he
    exact ⟨⟨_, he⟩, expand_injective hn i _ (expand_encode s _)⟩

end OAI.LinearAlgebra.MatrixExponent.Processor.SlotKey
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Processor.Controller
open Classical Diagonal OAI.LinearAlgebra.MatrixExponent.Processor.Vector
variable {F : Type} [Field F] [Fintype F] {N l n d r h B w : ℕ}
  {P : Format N l d n r h} {M : Bank (Fin n)} {A : Expansion F n h}
  {hn : 2 ≤ n} (C : Controller P A hn M B) {i : Fin n}

private def onLink (u x y : Worker r) := if x ≠ y ∧ (x = u ∨ y = u) then 1 else 0

private def gate (s : (Invocation (P := P) (A := A) (hn := hn) (M := M) (B := B) i)) (c : Class r) :=
  onLink (workerAt s) (A.src hn N s.report.val (.inr c)) (A.dst hn N s.report.val (.inr c))

variable [LinearOrder (Name n r)] [NeZero (N / 4)]

private theorem stream_eq (hw : N ≤ 2 ^ w) (s : (Invocation (P := P) (A := A) (hn := hn) (M := M) (B := B) i)) (c : Class r) (j : ℕ) :
    (C.numberInOrder.physicalBit s (.inr (.inr c)) j).toNat =
      if 0 < gate s c then
        if j < A.classWidth s.report.val c then (get w s (.inr (.inr c)) j).toNat else 0
      else 0 := by
  let e : Edge P B := .inr (.inr c)
  have he : 0 < gate s c ↔ source s e ≠ target s e ∧ incident s e := by
    unfold gate onLink
    simp only [e, class_here, source, target, Expansion.extraSrc, Expansion.extraDst,
      Function.comp_apply, Sum.elim_inr, ne_eq, Equiv.apply_eq_iff_eq]
    split_ifs <;> simp_all
  change (C.numberInOrder.physicalBit s e j).toNat = _
  simp only [← ite_and, he, and_assoc]
  change (C.numberInOrder.physicalBit s e j).toNat =
    if source s e ≠ target s e ∧ incident s e ∧ j < width s e then _ else _
  unfold physicalBit
  split_ifs with hh
  · rw [C.get_eq hw]
    have hkey : key P B e = .inr (.inr c) := rfl
    have hoff : offset P B e = 0 := rfl
    simp only [hoff, hkey, zero_mul, zero_add]
  · rfl

theorem packed_frame_stream (hw : Limits A N r (B * P.count) w)
    (hi : Fintype.card (Machine.Ports N l l) ≤ 2 ^ w)
    (ht : 2 ^ PacketKernel.height A (packetRows P B) < 2 ^ w)
    (idx : Name n r ↪ Coloring.B w) (a : Coloring.B w → PacketKernel.Spot r)
    (b : Coloring.B w → PackCode.Index (PacketKernel.height A (packetRows P B))) :
    packed (U := raw _) F (C.input (i := i)) (fun s j =>
      (C.numberInOrder.physicalBit s (.inr (.inr (chosen s (a j)))) (b j).val).toNat) 315 := by
  have : NeZero (3 * r) := ⟨by have := hw.pos; omega⟩
  let k (s : (Invocation (P := P) (A := A) (hn := hn) (M := M) (B := B) i)) (j : Coloring.B w) : Name n r := .inr (.inr (chosen s (a j)))
  have hkey := C.packed_chosen (i := i) hw hi idx a
  have hindex := packed.const (U := raw _) F (C.input (i := i)) (fun j => (b j).val)
    (m := 0) (by rw [pow_zero, mul_one]; exact hi)
  have hz := packed.const (U := raw _) F (C.input (i := i)) (fun _ : Coloring.B w => 0)
    (m := 0) (by rw [pow_zero, mul_one]; exact hi)
  have hg := C.packed_get hw hi k idx _ hkey (hindex.mono (by decide))
  have hf := C.packed_frame_width (i := i) hw hi a
  have hl (s : (Invocation (P := P) (A := A) (hn := hn) (M := M) (B := B) i)) (j : Coloring.B w) : A.classWidth s.report.val (chosen s (a j)) < 2 ^ w := by
    let c := chosen s (a j)
    let z : A.Alphabet hn N s.report.val c := (choice (symbols_exist s)) (.inr (.inr c))
    exact ((PacketKernel.symbol_width A (PacketKernel.memberIndex A hn _ c) z).trans
      (PacketKernel.capacity A _)).trans_lt ht
  have ok := hindex.select hf hg hz (fun _ j => (b j).isLt.trans ht) hl
  have hm := C.packed_class_pair (i := i) hw hi idx a onLink
  have hh : 1 < 2 ^ w := Nat.one_lt_pow (by have := hw.large; omega) (by decide)
  have hv := hz.select hm ok hz (fun _ _ => by positivity) (fun _ _ => by unfold onLink; split <;> omega)
  convert hv.mono (n := 315) (by decide) using 1
  funext s j
  exact C.stream_eq hw.bits s (chosen s (a j)) (b j).val

end OAI.LinearAlgebra.MatrixExponent.Processor.Controller
end
end
