import Conjectures.Bsd.FlatsIndstepSpeedBoxV1.Post
import Conjectures.Bsd.FlatsIndstepSpeedFromBoxV1.Budget

/- Adapted from openai/math, 25d68c071b4859f800ddbe07a3d51f37830104d2, Apache-2.0.
   OAI/NumberTheory/HeckeWeil/Flats/Speed/Box/Sparse.lean.
   Ported to the Goldbach interfaces with direct circuits and explicit estimates. -/

/-!
# Posting sparse chunks

Transport many chunks per slot along a permutation of slots,
with calls bounded in terms of active chunks. Compact at the sending end.
Use one letter to certify the receivers' knowledge of packed addresses.
-/

noncomputable section

namespace Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Box
open Stamp RadixWire Radix
open scoped Classical

namespace Mail

def active {k : ℕ} (m w : ℕ) (j : Fin k) := w * j.val < m

lemma pop_active (k m w : ℕ) :
    w * pop (active (k := k) m w) ≤ m + w := by
  rcases w.eq_zero_or_pos with rfl | wp
  · simp
  have f (j : Fin k) (h : active m w j) : j.val < m / w + 1 :=
    Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le wp).mpr (by rw [mul_comm]; exact h.le))
  have le : pop (active (k := k) m w) ≤ m / w + 1 := by
    nth_rw 1 [← Nat.card_fin (m / w + 1)]
    refine Nat.card_le_card_of_injective (fun j => ⟨_, f j.val j.property⟩) ?_
    exact fun _ _ e => Subtype.ext (Fin.ext (congrArg (@Fin.val (m / w + 1)) e))
  apply (Nat.mul_le_mul_left w le).trans
  rw [mul_add, mul_one]
  gcongr
  exact Nat.mul_div_le ..

variable {c : Scale} (f : Focus c)

def linear : Address f ≃ Fin (Nat.card (Address f)) :=
  finProdFinEquiv.trans (finCongr (by simp [Address, Batch, Slot, Nat.card_eq_fintype_card]))

lemma mail_large (c : Scale) : 32768 ≤ c.S := by
  obtain ⟨ak, am, a0, ar, ad, aS, _⟩ := c.levels
  omega

lemma mail_aux (c : Scale) : 2 ^ shield 1000100 ≤ c.S := by
  rw [c.S_eq]
  apply Scale.expLe
  rw [shield_eq]
  obtain ⟨_, m, r0, r, ds, _⟩ := c.levels
  omega

lemma mail_count (c : Scale) : count c ≤ c.S := by
  rw [count, c.r0_eq, ← pow_mul, c.S_eq]
  apply Scale.expLe
  rw [shield_eq]
  obtain ⟨_, m, r0, r, ds, _⟩ := c.levels
  omega

lemma mail_Sd : c.S ≤ f.d :=
  (show c.S ≤ c.s by rw [c.s_eq]; exact Nat.lt_two_pow_self.le).trans f.d_low

lemma mail_w : c.S * (2 * f.d) ≤ f.w := by
  have a : c.S ≤ c.s := by rw [c.s_eq]; exact Nat.lt_two_pow_self.le
  calc
    _ = f.d * (c.S * 2) := by ring
    _ ≤ f.d * (c.s * c.s) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul a (c.bit_bound.trans a))
    _ ≤ _ := by
      rw [f.w_eq, ← pow_two, shield_eq]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right c.s_pos (by decide))

lemma mail_dw : f.d ≤ f.w := by
  have h := mail_w f
  have h' : 2 * f.d ≤ c.S * (2 * f.d) :=
    Nat.le_mul_of_pos_left _ (by have := c.bit_bound; omega)
  omega

lemma mail_addr : width (Address f) ≤ 2 * f.d := by
  have h := (Nat.clog_le_of_le_pow (show count c ≤ 2 ^ count c from Nat.lt_two_pow_self.le)).trans
    ((mail_count c).trans (mail_Sd f))
  change width (Fin (count c) × Fin f.b) ≤ _
  rw [width_prod, width_fin, width_fin, f.b_eq, Nat.clog_pow _ _ (by decide : 1 < 2)]
  omega

lemma letter_width : width (Batch c → Address f) ≤ f.w := by
  rw [width_fun]
  change Nat.card (Fin (count c)) * _ ≤ _
  rw [Nat.card_fin]
  exact (Nat.mul_le_mul (mail_count c) (mail_addr f)).trans (mail_w f)

lemma mail_addr_w : width (Address f) ≤ f.w := by
  refine (mail_addr f).trans ?_
  exact (Nat.le_mul_of_pos_left _ (by have := c.bit_bound; omega : 0 < c.S)).trans (mail_w f)

lemma mail_card : Nat.card (Address f) ≤ f.b * c.S := by
  rw [Address, Batch, Slot, Nat.card_prod, Nat.card_fin, Nat.card_fin, mul_comm]
  exact Nat.mul_le_mul_left _ (mail_count c)

lemma mail_log : Nat.clog 2 (Nat.card (Address f)) ≤ f.w :=
  (Assemble.logBank _).trans (mail_addr_w f)

lemma mail_bp : 0 < f.b := by rw [f.b_eq]; positivity
lemma mail_wp : 0 < f.w := by rw [f.w_eq, f.binary, c.s_eq]; positivity

lemma mail_budget {c : Scale} {x y m n B : ℕ}
    (hx : x ≤ B * c.S ^ m) (hy : y ≤ B * c.S ^ n) {l : ℕ}
    (hm : m < l) (hn : n < l) :
    x + y ≤ B * c.S ^ l := by
  let a := max m n
  have hS := c.bit_bound
  have m' : x ≤ B * c.S ^ a := hx.trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (le_max_left ..)))
  have n' : y ≤ B * c.S ^ a := hy.trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (le_max_right ..)))
  calc
    _ ≤ B * c.S ^ a + B * c.S ^ a := Nat.add_le_add m' n'
    _ ≤ B * c.S ^ (a + 1) := by
      rw [← mul_two, pow_succ, ← mul_assoc]
      exact Nat.mul_le_mul_left _ hS
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (max_lt hm hn))

lemma mail_compact {I α : Type} [Bus α] {X Y : ℕ} (c : Scale)
    (hx : 0 < X) (hy : 0 < Y)
    (hi : Nat.card I ≤ X * c.S)
    (hw : width α ≤ Y) (hl : Nat.clog 2 (Nat.card I) ≤ Y) :
    compactCost I α ≤ X * Y * c.S ^ 3 := by
  have large := mail_large c
  have h : 1 + Nat.card I ≤ 2 * (X * c.S) := by
    have : 0 < X * c.S := Nat.mul_pos hx (by omega)
    omega
  have t : 1 + width α + Nat.clog 2 (Nat.card I) ≤ 3 * Y := by omega
  refine (Nat.mul_le_mul (Nat.mul_le_mul (mail_aux c) h) t).trans ?_
  calc
    _ = X * Y * (c.S ^ 2 * 6) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left (c.S ^ 2) (by omega : 6 ≤ c.S))

lemma mail_live {I : Type} [Finite I] {X Y : ℕ} (c : Scale)
    (hx : 0 < X) (hy : 0 < Y) (hi : Nat.card I ≤ X * c.S)
    (hl : Nat.clog 2 (Nat.card I) ≤ Y) (j : ℕ) :
    Gates (fun p : I → Prop => j < pop p) (X * Y * c.S ^ 2) := by
  by_cases hj : j ≤ Nat.card I
  · refine (RadixWire.Gates.lt_pop_const j hj).le ?_
    have large := mail_large c
    have hp : 1 ≤ X * c.S := Nat.mul_pos hx (by omega)
    calc
      _ ≤ 4096 * (X * c.S) * (2 * Y) + 8 * (2 * Y) := by gcongr <;> omega
      _ ≤ 4096 * (X * c.S) * (2 * Y) + 8 * (X * c.S) * (2 * Y) := by
        gcongr; exact Nat.le_mul_of_pos_right _ hp
      _ = X * Y * (c.S * 8208) := by ring
      _ ≤ _ := by rw [pow_two]; gcongr; omega
  · refine ((Cost.const _ False).le (Nat.zero_le _)).congr ?_
    intro p
    exact propext ⟨False.elim, fun h => hj (h.le.trans (pop_le p))⟩

abbrev Index (c : Scale) := Unit ⊕ Batch c

variable (want : Address f → Prop)

/-- At sender: packed address per original chunk. Same as `route`,
but using unpack to make the gates calculation easy. -/
def target := unpack want (linear f).symm

def route : Equiv.Perm (Address f) :=
  (compact want).trans (linear f).symm

def prepared (S : Words f) : Words f :=
  let chunks := pack want S
  fun p => chunks (linear f p)

/-- `tag`: receiving slot to sending slot. Witness `a`: packed address
at sender of each receiving chunk. Certificate via one call (letter)
plus posting by those addresses, for active batches only. -/
def sparse (tag : Slot f → Slot f) (S R : Words f) (a : Map f) :
    Index c → Query f.b f.w :=
  let goals := target f want
  let q := letter (letter_width f) tag (fun i j => a (j, i)) (fun i j => goals (j, i))
  let m := pop want
  concat (fun _ => q) (post f a (prepared f want S) R (active m f.b))

lemma sparse_gates :
    Gates (fun p : _ × _ × _ × _ × _ =>
      sparse f p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      (f.hop * c.S ^ shield 20000) := by
  let X := (Address f → Prop) × (Slot f → Slot f) × Words f × Words f × Map f
  let Δ := Deck.own X
  have v := Cost.own X
  have ht : Cost Δ (fun p : X => target f p.1) (f.hop * c.S ^ 3) := by
    have h := (v.fst.pair (Cost.const Δ (fun i => (linear f).symm i))).map unpack_gates
    exact h.le (by simp only [zero_add]; exact mail_compact c (mail_bp f) (mail_wp f) (mail_card f) (mail_addr_w f) (mail_log f))
  have hx : Cost Δ (fun p : X => fun i : Slot f => fun j : Batch c => p.2.2.2.2 (j,i)) 0 :=
    Cost.piZero fun i => Cost.piZero fun j => v.snd.snd.snd.snd.eval (j,i)
  have hy : Cost Δ (fun p : X => fun i : Slot f => fun j : Batch c => target f p.1 (j,i))
      (f.hop * c.S ^ 3) := by
    rw [← add_zero (f.hop * _)]
    apply ht.bind
    exact Cost.piZero fun i => Cost.piZero fun j =>
      (Cost.last Δ (fun p : X => target f p.1)).eval (j,i)
  have hq := (v.snd.fst.pair (hx.pair hy)).map (letter_gates (letter_width f))
  have hg : Cost Δ (fun p : X => fun _ : Unit => letter (letter_width f) p.2.1
      (fun i j => p.2.2.2.2 (j,i)) (fun i j => target f p.1 (j,i))) (f.hop * c.S ^ 3) := by
    have copy : Gates (fun z : Query f.b f.w => fun _ : Unit => z) 0 :=
      Cost.piZero fun _ => Cost.own _
    simpa only [zero_add, add_zero] using! hq.map copy
  have hp : Cost Δ (fun p : X => prepared f p.1 p.2.2.1) (f.hop * c.S ^ 3) := by
    have h := (v.fst.pair v.snd.snd.fst).map pack_gates
    have put : Gates (fun x : Fin (Nat.card (Address f)) → Bits f.w =>
        fun a : Address f => x (linear f a)) 0 := Cost.piZero fun a => (Cost.own _).eval _
    exact (h.map put).le (by simp only [zero_add, add_zero]; exact mail_compact c (mail_bp f) (mail_wp f) (mail_card f) (width_bits f.w).le (mail_log f))
  have ha : Cost Δ (fun p : X => active (k := count c) (pop p.1) f.b)
      (f.hop * c.S ^ 3) := by
    have a : Cost Δ (fun p : X => active (k := count c) (pop p.1) f.b)
        (Nat.card (Batch c) * (f.b * f.w * c.S ^ 2)) := by
      apply Cost.piConst
      intro i
      exact (v.fst.map (mail_live c (mail_bp f) (mail_wp f) (mail_card f) (mail_log f)
        (f.b * i.val))).le (by omega)
    refine a.le ?_
    change Nat.card (Fin (count c)) * _ ≤ _
    rw [Nat.card_fin, Focus.hop, mul_comm (count c)]
    exact (Nat.mul_le_mul_left _ (mail_count c)).trans_eq (by ring)
  have hposts := (v.snd.snd.snd.snd.pair (hp.pair (v.snd.snd.snd.fst.pair ha))).map (post_gates f)
  refine ((hg.pair hposts).map concat_gates).le ?_
  simp only [zero_add,add_zero]
  exact mail_budget le_rfl
    (mail_budget (mail_budget le_rfl le_rfl (l := 4) (by decide) (by decide))
      le_rfl (l := 10001) (by decide) (by rw [shield_eq]; decide))
    (by rw [shield_eq]; decide) (by rw [shield_eq]; decide)

lemma uses_sparse (tag : Slot f → Slot f) (S R : Words f) (a : Map f) :
    f.b * uses (sparse f want tag S R a) ≤ 2 * f.b + pop want := by
  simp only [sparse, letter, uses_concat, uses_unit, uses_post]
  rw [mul_add, mul_one]
  have := pop_active (count c) (pop want) f.b
  omega

lemma prep_eq (S : Words f) (p) :
    prepared f want S (route f want p) = S p :=
  congrArg S ((route f want).symm_apply_apply p)

lemma packed (p) (h : want p) :
    active (pop want) f.b (route f want p).1 := by
  have le : (linear f (route f want p)).val < pop want := by
    simpa [route] using (compact_lt want p).mpr h
  exact lt_of_le_of_lt (Nat.le_add_left ..) le

variable (tag : Perm f)

def back : Equiv.Perm (Address f) :=
  Equiv.prodCongr (Equiv.refl _) tag

def destination : Equiv.Perm (Address f) :=
  (back f tag).trans (route f want)

lemma pass_sparse (S R : Words f) (a : Map f)
    (off : ∀ p, ¬want (back f tag p) → S (back f tag p) = R p) :
    Pass (sparse f want tag S R a) ↔
      a = destination f want tag ∧ ∀ p, S (back f tag p) = R p := by
  simp only [sparse, pass_concat, pass_unit, good_letter, tag.bijective, true_and]
  have auth : (∀ i, (fun j => target f want (j, tag i)) = (fun j => a (j, i))) ↔
      a = destination f want tag :=
    ⟨fun h => funext (fun p => (congrFun (h p.2) p.1).symm), by rintro rfl; exact fun _ => rfl⟩
  rw [auth]
  apply and_congr_right
  rintro rfl
  rw [pass_post]
  · simp only [destination, Equiv.trans_apply, prep_eq]
  · intro p dead
    rw [destination, Equiv.trans_apply, prep_eq]
    apply off
    exact fun hp => dead (packed f want _ hp)

end Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Box.Mail

end
