import Mathlib
import Conjectures.Bsd.ClosureShaFlatsIndstepV1
import Conjectures.Bsd.FlatsIndstepSpeedRadixV1.PairCore

/- SPDX-License-Identifier: Apache-2.0
   Based on openai/math, sources under HeckeWeil/Flats
   https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/HeckeWeil/Flats
   Near, Balance, Sign, Stamp and Stamp/*.lean. See LICENSE and
   https://www.apache.org/licenses/LICENSE-2.0

   Adapted the block and lattice arguments to the fixed price and balance interfaces.
   The circuit proof below uses explicit gate compositions, compaction of occupied
   slots, biased natural sums and exact comparison after clearing denominators.
   The final bound is linear times one logarithmic factor. -/

noncomputable section

open scoped Classical
open Conjectures.Bsd.PatchUpperFaithfulV3.V3

/- Coefficient bounds, balance of products, and broadcast over the connected positive edges. -/

namespace Conjectures.Bsd.PatchUpperFaithfulV3.V3

structure Coeff (n : ℕ) (x : ℚ) : Prop where
  whole : ∃ d : ℤ, x = d
  bound : |x| ≤ 2 ^ n

variable {ι : Type*} {m n : ℕ} {x y : ℚ}

lemma pow2_zmono {a b : ℤ} (h : a ≤ b) : (2 : ℚ) ^ a ≤ (2 : ℚ) ^ b :=
  zpow_right_mono₀ (by norm_num) h

lemma abs_sum_bits_int [Fintype ι] {a b : ℤ} {f : ι → ℚ} (h : ∀ i, |f i| ≤ 2 ^ a)
    (le : (Nat.clog 2 (Nat.card ι) : ℤ) + a ≤ b) : |∑ i, f i| ≤ 2 ^ b := by
  have hc : (Nat.card ι : ℚ) ≤ (2 : ℚ) ^ (Nat.clog 2 (Nat.card ι)) := by
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) (Nat.card ι)
  apply (Finset.abs_sum_le_sum_abs ..).trans
  refine (Finset.sum_le_sum (fun i _ => h i)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card]
  apply (mul_le_mul_of_nonneg_right hc (by positivity)).trans
  rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]
  exact pow2_zmono le

theorem abs_sum_bits [Fintype ι] {f : ι → ℚ} (h : ∀ i, |f i| ≤ 2 ^ m)
    (hn : Nat.clog 2 (Nat.card ι) + m ≤ n) :
    |∑ i, f i| ≤ 2 ^ n := by
  simp only [← zpow_natCast] at *
  exact abs_sum_bits_int h (by omega)

namespace Coeff

theorem mono (h : Coeff m x) (hm : m ≤ n) : Coeff n x :=
  ⟨h.whole, h.bound.trans (by gcongr; norm_num)⟩

theorem zero : Coeff n 0 :=
  ⟨⟨0, by simp⟩, by simp⟩

theorem one : Coeff n 1 :=
  ⟨⟨1, by simp⟩, by rw [abs_one]; exact one_le_pow₀ (by norm_num)⟩

theorem neg (h : Coeff n x) : Coeff n (-x) := by
  obtain ⟨d, rfl⟩ := h.whole
  exact ⟨⟨-d, by simp⟩, by simpa using h.bound⟩

theorem sign (s : SignType) : Coeff 0 (s : ℚ) := by
  have h : Coeff 0 (-1) := one.neg
  rcases s.trichotomy with e | e | e <;> simp [e, zero, one, h]

theorem mul (h : Coeff m x) (g : Coeff n y) : Coeff (m + n) (x * y) := by
  constructor
  · obtain ⟨d, rfl⟩ := h.whole
    obtain ⟨e, rfl⟩ := g.whole
    exact ⟨d * e, by simp⟩
  · rw [abs_mul, pow_add]; gcongr
    · exact h.bound
    · exact g.bound

theorem prod [Fintype ι] {f : ι → ℚ} {b : ι → ℕ} (h : ∀ i, Coeff (b i) (f i)) :
    Coeff (∑ i, b i) (∏ i, f i) := by
  classical
  induction Finset.univ (α := ι) using Finset.induction_on with
  | empty => simp [one]
  | @insert _ _ hi ih => simp only [Finset.prod_insert hi, Finset.sum_insert hi]; exact (h _).mul ih

theorem prod_zero [Fintype ι] {f : ι → ℚ} (h : ∀ i, Coeff 0 (f i)) :
    Coeff 0 (∏ i, f i) := by
  simpa using prod (b := fun _ => 0) h

theorem sum [Fintype ι] {f : ι → ℚ} (h : ∀ i, Coeff m (f i))
    (hn : Nat.clog 2 (Nat.card ι) + m ≤ n) :
    Coeff n (∑ i, f i) := by
  constructor
  · choose d e using fun i => (h i).whole
    exact ⟨∑ i, d i, by simp [e]⟩
  · exact abs_sum_bits (fun i => (h i).bound) hn

end Coeff

namespace EntV3

variable {e d : ℤ} {x y : ℚ}

theorem zero : EntV3 e 0 := ⟨0, by simp⟩
theorem one : EntV3 0 1 := ⟨1, by simp⟩
theorem whole {x : ℚ} (h : ∃ d : ℤ, x = d) : EntV3 0 x := by simpa [EntV3]
theorem int (d : ℤ) : EntV3 0 d := whole ⟨_, rfl⟩
theorem power : EntV3 e (2 ^ e) := ⟨1, by simp⟩

theorem mul (h : EntV3 e x) (j : EntV3 d y) : EntV3 (e + d) (x * y) := by
  obtain ⟨i, rfl⟩ := h; obtain ⟨j, rfl⟩ := j
  exact ⟨i * j, by push_cast; rw [zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]; ring⟩

theorem mono (h : EntV3 e x) (le : d ≤ e) : EntV3 d x := by
  obtain ⟨i, rfl⟩ := h
  use 2 ^ (e - d).toNat * i
  push_cast
  rw [← mul_assoc, ← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0),
    show d + (e - d).toNat = e by omega]

theorem sum {ι : Type*} [Fintype ι] {f : ι → ℚ} (h : ∀ i, EntV3 e (f i)) :
    EntV3 e (∑ i, f i) := by
  choose d hd using h
  exact ⟨∑ i, d i, by simp [hd, Finset.mul_sum]⟩

end EntV3

namespace BalanceV3

variable {L H m n z : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ]
  {lo hi : ι → ℕ} {lo' hi' : κ → ℕ} {f : ι → ℚ} {g : κ → ℚ}

theorem mono (h : BalanceV3 L H m lo hi f) (le : m ≤ n) :
    BalanceV3 L H n lo hi f where
  low t c r := (h.low t c r).trans (pow2_zmono (by omega))
  high t c r := (h.high t c r).mono (by gcongr)

theorem transfer (h : BalanceV3 L H m lo hi f)
    (eq : ∀ t : ℕ → ℕ → ℚ,
      ∑ j, g j * t (lo' j) (hi' j) = ∑ i, f i * t (lo i) (hi i)) :
    BalanceV3 L H m lo' hi' g where
  low t c r := by rw [eq (fun l _ => t l)]; exact h.low t c r
  high t c r := by rw [eq]; exact h.high t c r

theorem pair (hf : BalanceV3 L H m lo hi f) (hg : BalanceV3 L H n lo' hi' g) :
    BalanceV3 L H (m + n) (fun p : ι × κ => lo p.1 + lo' p.2)
      (fun p => hi p.1 + hi' p.2) (fun p => f p.1 * g p.2) := by
  constructor
  · intro t c ht
    let t' l := ∑ j, g j * t (l + lo' j)
    have hu l : |t' l| ≤ 2 ^ (c + n + ↑(L * l)) := by
      rw [add_right_comm]
      apply hg.low (fun b => t (l + b))
      intro b; simpa only [Nat.mul_add, Nat.cast_add, add_assoc] using ht (l + b)
    rw [Fintype.sum_prod_type]
    simp only [mul_assoc, ← Finset.mul_sum]
    rw [show c + ↑(m + n) = c + n + m by omega]
    exact hf.low t' _ hu
  · intro t c ht
    let t' l u := ∑ j, g j * t (l + lo' j) (u + hi' j)
    have hu l u : EntV3 (c - ↑(L * n) - ↑(H * u)) (t' l u) := by
      rw [sub_right_comm]
      apply hg.high (fun a b => t (l + a) (u + b))
      intro a b; simpa only [Nat.mul_add, Nat.cast_add, sub_add_eq_sub_sub] using ht (l + a) (u + b)
    rw [Fintype.sum_prod_type]
    simp only [mul_assoc, ← Finset.mul_sum]
    rw [show c - ↑(L * (m + n)) = c - ↑(L * n) - ↑(L * m) by rw [Nat.mul_add]; omega]
    exact hf.high t' _ hu

theorem unit [Unique ι] {x : ℚ} (b : |x| ≤ 2 ^ m) (e : EntV3 (-↑(L * m)) x) :
    BalanceV3 L H m (fun _ : ι => 0) (fun _ => 0) (fun _ => x) := by
  constructor
  · intro t c ht
    rw [Fintype.sum_unique, abs_mul]
    have t0 : |t 0| ≤ 2 ^ c := by simpa using ht 0
    rw [add_comm, zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0), zpow_natCast]
    exact mul_le_mul b t0 (by positivity) (by positivity)
  · intro t c ht
    rw [Fintype.sum_unique]
    have t0 : EntV3 c (t 0 0) := by simpa using ht 0 0
    exact (e.mul t0).mono (by omega)

theorem pi {ι : Type} [Fintype ι] {J : ι → Type} [∀ i, Fintype (J i)]
    {f : ∀ i, J i → ℚ} {mass : ι → ℕ} {lo hi : ∀ i, J i → ℕ}
    (h : ∀ i, BalanceV3 L H (mass i) (lo i) (hi i) (f i))
    [Fintype (∀ i, J i)] :
    BalanceV3 L H (∑ i, mass i)
      (fun x : ∀ i, J i => ∑ i, lo i (x i)) (fun x => ∑ i, hi i (x i))
      (fun x => ∏ i, f i (x i)) := by
  cases isEmpty_or_nonempty ι
  · simp only [Finset.univ_eq_empty, Finset.sum_empty, Finset.prod_empty]
    exact unit (by norm_num) (by simpa using EntV3.one)
  · let i : ι := Classical.ofNonempty
    have tail := pi (fun j : {j // j ≠ i} => h j.val)
    rw [Fintype.sum_eq_add_sum_subtype_ne _ i]
    apply ((h i).pair tail).transfer
    intro t
    apply Fintype.sum_equiv (Equiv.piSplitAt i J)
    intro x
    rw [Fintype.prod_eq_mul_prod_subtype_ne _ i,
      Fintype.sum_eq_add_sum_subtype_ne (fun j => lo j (x j)) i,
      Fintype.sum_eq_add_sum_subtype_ne (fun j => hi j (x j)) i]
    rfl
termination_by Fintype.card ι
decreasing_by
  exact Fintype.card_subtype_lt (x := i) (by simp)

theorem high_of_ent (h : ∀ i, EntV3 (↑(H * hi i) - ↑(L * m)) (f i))
    (t : ℕ → ℕ → ℚ) (c : ℤ) (ht : ∀ l j, EntV3 (c - ↑(H * j)) (t l j)) :
    EntV3 (c - ↑(L * m)) (∑ i, f i * t (lo i) (hi i)) :=
  EntV3.sum fun i => ((h i).mul (ht _ _)).mono (by omega)

end BalanceV3

end Conjectures.Bsd.PatchUpperFaithfulV3.V3

namespace Conjectures.Bsd.ShaFlatsIndstepV1.Stamp

theorem cast_sign_prod {R ι : Type*} [CommRing R] (t : Finset ι) (f : ι → SignType) :
    ((∏ i ∈ t, f i : SignType) : R) = ∏ i ∈ t, (f i : R) :=
  map_prod SignType.castHom f t

end Conjectures.Bsd.ShaFlatsIndstepV1.Stamp

namespace Conjectures.Bsd.ShaFlatsIndstepV1.Stamp

section

variable {S D : Type} [Fintype D]

abbrev Stock {D : Type} (q : D → ℕ) := ∀ i, Bits (q i)

def qty (q : D → ℕ) := ∑ i, q i

lemma le_qty (q : D → ℕ) (i) : q i ≤ qty q :=
  Finset.single_le_sum (f := q) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)

lemma qty_zero : qty (0 : D → ℕ) = 0 := by simp [qty]

lemma qty_add (p q : D → ℕ) : qty (p + q) = qty p + qty q := by
  simp [qty, Finset.sum_add_distrib]

lemma qty_sum {I : Type} [Fintype I] (q : I → D → ℕ) :
    qty (∑ i, q i) = ∑ i, qty (q i) := by
  simp only [qty, Finset.sum_apply]
  rw [Finset.sum_comm]

lemma qty_smul (n : ℕ) (q : D → ℕ) : qty (n • q) = n * qty q := by
  simp [qty, Finset.mul_sum]

lemma qty_single (i : D) [DecidableEq D] (n : ℕ) :
    qty (Pi.single i n : D → ℕ) = n := by
  simp [qty, Pi.single_apply]

lemma bits_card (n : ℕ) : Fintype.card (Bits n) = 2 ^ n := by
  simp [Bits]

lemma stock_card (q : D → ℕ) : Fintype.card (Stock q) = 2 ^ qty q := by
  simp [Stock, Fintype.card_pi, qty, Finset.prod_pow_eq_pow_sum]

lemma pins_card (q : D → ℕ) : Fintype.card (Pins q) = 2 ^ (2 * qty q) := by
  rw [mul_comm, qty, Finset.sum_mul]
  simp [Pins, Fintype.card_pi, ← pow_mul,
    Finset.prod_pow_eq_pow_sum]

namespace Request

variable (r : Request S D)

def scale (n : ℕ) : Request S D :=
  ⟨r.edge, n • r.width, n * r.mark⟩

lemma mass_scale (n : ℕ) : (r.scale n).mass = n * r.mass := by
  change qty (n • r.width) + _ = n * (qty r.width + _)
  rw [qty_smul, Nat.mul_add]; rfl

lemma qty_le : qty r.width ≤ r.mass := Nat.le_add_right ..

lemma mark_le : r.mark ≤ r.mass := Nat.le_add_left ..

lemma width_le (i) : r.width i ≤ r.mass := (le_qty _ _).trans r.qty_le

lemma card_le : Fintype.card (Pins r.width) ≤ 2 ^ (2 * r.mass) := by
  rw [pins_card]; exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ r.qty_le)

end Request

namespace Market

variable (M : Market)

instance : Nontrivial M.S := Fintype.one_lt_card_iff_nontrivial.mp M.size

def Live (a : M.A) : Prop := 0 < M.cost a

def At (s : M.S) (a : M.A) : Prop := ∃ t, M.edge a t = s

lemma exists_at (s : M.S) : ∃ a, M.Live a ∧ M.At s a := by
  by_contra! h
  obtain ⟨s', ne⟩ := exists_ne s
  exact ne (M.connected (· = s)
    (fun a ha => iff_of_false (fun e => h a ha ⟨_, e⟩) (fun e => h a ha ⟨_, e⟩))
    s s' rfl)

def root := Classical.ofNonempty (α := M.S)

def via (s : M.S) := (M.exists_at s).choose

lemma via_live (s) : M.Live (M.via s) := (M.exists_at s).choose_spec.1
lemma via_at (s) : M.At s (M.via s) := (M.exists_at s).choose_spec.2

def publicLen (d : ℕ) (a : M.A) := if M.Live a then d else 0

lemma public_add (d e) : M.publicLen (d + e) = M.publicLen d + M.publicLen e := by
  ext; simp [publicLen]; split <;> simp

lemma public_sum {I : Type} [Fintype I] (d : I → ℕ) :
    M.publicLen (∑ i, d i) = ∑ i, M.publicLen (d i) := by
  ext a; by_cases h : M.Live a <;> simp [publicLen, h]

lemma public_zero : M.publicLen 0 = 0 := by ext; simp [publicLen]

lemma public_mul (d) : M.publicLen d = d • M.publicLen 1 := by
  ext a; by_cases h : M.Live a <;> simp [publicLen, h]

def markHom : (M.A → ℕ) →+ ℕ where
  toFun q := ∑ a, if M.cost a = 0 then q a else 0
  map_zero' := by simp
  map_add' _ _ := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by split <;> simp

def charge : (M.A → ℕ) →+ ℝ where
  toFun q := ∑ a, q a * (M.cost a : ℝ)
  map_zero' := by simp
  map_add' _ _ := by simp [add_mul, Finset.sum_add_distrib]

lemma mark_eq (q) : M.markHom q = ∑ a, if M.cost a = 0 then q a else 0 := rfl

lemma mark_public (d) : M.markHom (M.publicLen d) = 0 := by
  apply Finset.sum_eq_zero
  intro a _
  split
  · simp [publicLen, Live, *]
  · rfl

lemma charge_eq (q) : M.charge q = ∑ a, q a * (M.cost a : ℝ) := rfl

lemma costs_nn (a) : 0 ≤ (M.cost a : ℝ) := by exact_mod_cast M.nn a

lemma charge_nn (q) : 0 ≤ M.charge q :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (M.costs_nn _)

lemma charge_single [DecidableEq M.A] (a : M.A) (d) :
    M.charge (Pi.single a d) = d * (M.cost a : ℝ) := by
  simp [charge_eq, Pi.single_apply]

lemma mark_single [DecidableEq M.A] (a : M.A) (d) :
    M.markHom (Pi.single a d) = if M.cost a = 0 then d else 0 := by
  rw [mark_eq, Fintype.sum_eq_single a]
  · simp
  · intro b ne; simp [ne]

lemma charge_public (d) :
    M.charge (M.publicLen d) = d * M.charge (M.publicLen 1) := by
  rw [M.public_mul d, map_nsmul, nsmul_eq_mul]

def overhead : ℕ := max (qty (M.publicLen 1)) ⌈M.charge (M.publicLen 1)⌉₊

lemma public_charge (d) : M.charge (M.publicLen d) ≤ d * (M.overhead : ℝ) := by
  rw [charge_public]
  gcongr
  exact (Nat.le_ceil _).trans (by unfold overhead; gcongr; exact le_max_right ..)

lemma public_qty (d) : qty (M.publicLen d) ≤ d * M.overhead := by
  rw [M.public_mul d, qty_smul]
  exact Nat.mul_le_mul_left _ (le_max_left ..)

end Market

end

section

def keep (p : Prop) (s : SignType) : SignType := if p then s else 0

namespace Market

variable {M : Market} {d : ℕ}

def Sees (M : Market) (s : M.S) {q : M.A → ℕ} (y y' : Stock q) : Prop :=
  ∀ a, M.At s a → y a = y' a

lemma common {X} (f : M.S → X)
    (h : ∀ a, M.Live a → f (M.edge a false) = f (M.edge a true))
    (s t : M.S) : f s = f t :=
  M.connected (fun t => f s = f t) (fun a ha => by rw [h a ha]) s t rfl

def tell (M : Market) (x : Bits d) : Stock (M.publicLen d) :=
  fun a i => x ⟨i.val, i.isLt.trans_le (by simp [publicLen]; split <;> omega)⟩

def hear (s : M.S) (y : Stock (M.publicLen d)) : Bits d :=
  fun i => y (M.via s) ⟨i.val, by simp [publicLen, M.via_live s]⟩

def audible (s : M.S) (y : Stock (M.publicLen d)) : Prop :=
  M.Sees s (M.tell (hear s y)) y

lemma hear_tell (s : M.S) (x : Bits d) : hear s (M.tell x) = x := rfl

lemma audible_tell (s : M.S) (x : Bits d) : audible s (M.tell x) := fun _ _ => rfl

variable {s : M.S} {y y' : Stock (M.publicLen d)}

lemma Sees.hear_eq (h : M.Sees s y y') : hear s y = hear s y' :=
  funext fun _ => congrFun (h _ (M.via_at s)) _

lemma Sees.audible_eq (h : M.Sees s y y') : audible s y = audible s y' := by
  unfold audible
  rw [h.hear_eq]
  unfold Sees
  exact propext (forall_congr' fun a => forall_congr' fun ha => by rw [h a ha])

lemma tell_injective : Function.Injective (M.tell (d := d)) :=
  Function.LeftInverse.injective (hear_tell M.root)

lemma of_audible (h : ∀ s, audible s y) : ∃ x, M.tell x = y := by
  have c := common (fun s => hear s y) (by
    intro a ha
    have e := (h (M.edge a false) a ⟨_, rfl⟩).trans
      (h (M.edge a true) a ⟨_, rfl⟩).symm
    exact funext fun i => congrFun e ⟨i.val, by rw [publicLen, ite_eq_left ha]; exact i.isLt⟩)
  exact ⟨hear M.root y, funext fun a => by
    rw [c M.root (M.edge a false)]; exact h _ _ ⟨_, rfl⟩⟩

lemma sum_broadcast (F : M.S → Bits d → SignType) :
    (∑ y : Stock (M.publicLen d), ∏ s, (keep (audible s y) (F s (hear s y)) : ℚ)) =
      ∑ x, ∏ s, (F s x : ℚ) := by
  symm
  refine Fintype.sum_of_injective M.tell tell_injective _ _ ?_ ?_
  · intro y hy
    obtain ⟨s, hs⟩ := not_forall.mp (mt of_audible hy)
    exact Finset.prod_eq_zero (Finset.mem_univ s) (by simp [keep, hs])
  · simp [keep, audible_tell, hear_tell]

def here (M : Market) (x : SignType) (s : M.S) := if s = M.root then x else 1

lemma prod_here (M : Market) (x : SignType) : ∏ s, M.here x s = x := by simp [here]

lemma here_cast (M : Market) (x : SignType) :
    ∏ s, (M.here x s : ℚ) = x := by rw [← cast_sign_prod, prod_here]

end Market

end

section

open ErhDzBsd.NumberTheory.Transcendence Tensor

variable {S D : Type}

def rim (e : D → Bool → S) (q : D → ℕ) : Layout S (Pins q) :=
  Layout.pi fun i => Layout.pi fun t => Layout.atom (e i t) _

def Request.layout (r : Request S D) := rim r.edge r.width

lemma Request.rel (r : Request S D) (s : S) (x y : Pins r.width) :
    r.layout.rel s x y ↔ ∀ i t, r.edge i t = s → x i t = y i t := by
  simp [layout, rim, eq_comm]

structure Term (M : Market) (r : Request M.S D) where
  width : M.A → ℕ
  sign : M.S → Pins r.width → Stock width → SignType
  local_sign (s) {x x' y y'} : r.layout.rel s x x' → M.Sees s y y' →
    sign s x y = sign s x' y'

namespace Term

variable {M : Market} {r : Request M.S D} (T : Term M r)

def core (x : Pins r.width) : ℚ := ∑ y, ∏ s, (T.sign s x y : ℚ)

lemma core_coeff (x) : Coeff (qty T.width) (T.core x) :=
  Coeff.sum (fun _ => Coeff.prod_zero (fun _ => Coeff.sign _)) (by
    rw [Nat.card_eq_fintype_card, stock_card, add_zero, Nat.clog_pow]; decide)

def mul (a : SignType) : Term M r where
  width := T.width
  sign s x y := M.here a s * T.sign s x y
  local_sign s _ _ _ _ h g := congrArg _ (T.local_sign s h g)

lemma core_mul (a : SignType) (x) : (T.mul a).core x = (a : ℚ) * T.core x := by
  simp [core, mul, Finset.prod_mul_distrib, M.here_cast, Finset.mul_sum]
  rfl

open Market

variable [Fintype D]

def index (r : Request S D) : Bits (2 * qty r.width) ≃ Pins r.width :=
  Fintype.equivOfCardEq (by rw [bits_card, pins_card])

def fallback (M : Market) (r : Request M.S D) (f : Pins r.width → SignType) : Term M r where
  width := M.publicLen (2 * qty r.width)
  sign s x y :=
    keep (audible s y)
      (let z := index r (hear s y); keep (r.layout.rel s x z) (M.here (f z) s))
  local_sign s _ _ _ _ h g := by
    rw [g.audible_eq, g.hear_eq]
    congr 1
    dsimp only
    congr 1
    exact propext ⟨fun j => r.layout.trans (r.layout.symm h) j,
      fun j => r.layout.trans h j⟩

lemma core_fallback (f : Pins r.width → SignType) (x) :
    (fallback M r f).core x = (f x : ℚ) := by
  let F s z := keep (r.layout.rel s x z) (M.here (f z) s)
  refine (sum_broadcast (fun s b => F s (index r b))).trans ?_
  rw [Equiv.sum_comp (index r) (fun z => ∏ s, (F s z : ℚ)), Fintype.sum_eq_single x]
  · simp [F, keep, M.here_cast]
  · intro z ne
    obtain ⟨s, h⟩ := not_forall.mp (mt r.layout.separate (Ne.symm ne))
    exact Finset.prod_eq_zero (Finset.mem_univ s) (by simp [F, keep, h])

end Term

end

section

open Filter

variable {D : Type}

structure Leaf (M : Market) (r : Request M.S D) extends Term M r where
  exponent : ℤ
  lo : ℕ
  hi : ℕ

def Leaf.ticket {M : Market} {r : Request M.S D} (l : Leaf M r) (x : Pins r.width) : ℚ :=
  2 ^ l.exponent * l.core x

structure Block (M : Market) (r : Request M.S D) where
  J : Type
  [finite : Fintype J]
  leaf : J → Leaf M r
  reserve : ℝ

instance {D : Type} {M : Market} {r : Request M.S D} (B : Block M r) : Fintype B.J := B.finite

namespace Block

variable {M : Market} {r : Request M.S D}

def len (B : Block M r) := Nat.clog 2 (Fintype.card B.J)

def packed (B : Block M r) (j : B.J) :=
  (B.leaf j).width + M.publicLen B.len

variable [Fintype D]

structure Fits (B : Block M r) (s : ℕ) : Prop where
  mass : r.mass ≤ s
  card : Fintype.card B.J ≤ s
  width (j) : qty (B.leaf j).width ≤ s
  exponent (j) : (B.leaf j).exponent.natAbs ≤ s
  lo (j) : (B.leaf j).lo ≤ s
  hi (j) : (B.leaf j).hi ≤ s

structure Good (B : Block M r) (N L H : ℕ) : Prop where
  pos : 0 < r.mass
  total (x) : ∑ j, (B.leaf j).ticket x = ask x
  balance (x) : BalanceV3 L H (N * r.mass)
    (fun j => (B.leaf j).lo) (fun j => (B.leaf j).hi) (fun j => (B.leaf j).ticket x)
  width (j) : qty (B.packed j) ≤ N * r.mass
  mark (j) : M.markHom (B.packed j) ≤ r.mark
  charge (j) : M.charge (B.packed j) ≤ B.reserve + N * ((B.leaf j).lo + ((B.leaf j).hi : ℝ))

variable {B : Block M r} {s s' N N' L H : ℕ}

lemma Fits.mono (h : B.Fits s) (le : s ≤ s') : B.Fits s' :=
  ⟨h.mass.trans le, h.card.trans le, fun j => (h.width j).trans le,
    fun j => (h.exponent j).trans le, fun j => (h.lo j).trans le, fun j => (h.hi j).trans le⟩

lemma Good.mono (h : B.Good N L H) (le : N ≤ N') : B.Good N' L H where
  pos := h.pos
  total := h.total
  balance x := (h.balance x).mono (by gcongr)
  width j := (h.width j).trans (by gcongr)
  mark := h.mark
  charge j := (h.charge j).trans (by gcongr)

lemma fits (B : Block M r) : ∀ᶠ s in atTop, B.Fits s := by
  have h (j : B.J) : ∀ᶠ s in atTop, qty (B.leaf j).width ≤ s ∧
      (B.leaf j).exponent.natAbs ≤ s ∧ (B.leaf j).lo ≤ s ∧ (B.leaf j).hi ≤ s :=
    (eventually_ge_atTop _).and ((eventually_ge_atTop _).and
      ((eventually_ge_atTop _).and (eventually_ge_atTop _)))
  filter_upwards [eventually_all.mpr h, eventually_ge_atTop r.mass,
    eventually_ge_atTop (Fintype.card B.J)] with _ h m c
  exact ⟨m, c, fun j => (h j).1, fun j => (h j).2.1, fun j => (h j).2.2.1, fun j => (h j).2.2.2⟩

end Block

variable {M : Market} {r : Request M.S D}

def requestSign {q : D → ℕ} (x : Pins q) : SignType :=
  if ask x = 0 then 0 else 1

lemma rs (x : Pins r.width) : (requestSign x : ℚ) = ask x := by
  unfold requestSign ask
  split <;> split <;> simp_all

lemma rs_coeff {q : D → ℕ} (x : Pins q) : Coeff 0 (ask x) := by
  unfold ask; split
  · exact Coeff.one
  · exact Coeff.zero

variable [Fintype D]

def serve (M : Market) (r : Request M.S D) : Block M r where
  J := Unit
  leaf _ := ⟨Term.fallback M r requestSign, 0, 0, 0⟩
  reserve := 2 * r.mass * M.overhead

lemma serve_total (x : Pins r.width) (j : (serve M r).J) :
    ((serve M r).leaf j).ticket x = ask x := by
  simp [serve, Leaf.ticket, Term.core_fallback, rs]

lemma serve_good {L H} (hr : 0 < r.mass) : (serve M r).Good (2 * M.overhead) L H := by
  let : Unique (serve M r).J := inferInstanceAs (Unique Unit)
  have len : (serve M r).len = 0 := by simp [Block.len]
  have e j : (serve M r).packed j = M.publicLen (2 * qty r.width) := by
    rw [Block.packed, len, M.public_zero, add_zero]; rfl
  exact {
    pos := hr
    total := fun x => by rw [Fintype.sum_unique, serve_total]
    balance := fun x => by
      simp only [serve_total]
      exact (BalanceV3.unit (rs_coeff x).bound
        (by simpa using EntV3.whole (rs_coeff x).whole)).mono (Nat.zero_le _)
    width := fun j => by
      rw [e, mul_right_comm]
      exact (M.public_qty _).trans (by gcongr; exact r.qty_le)
    mark := fun j => by rw [e, M.mark_public]; exact Nat.zero_le _
    charge := fun j => by
      rw [e]
      apply le_add_of_le_of_nonneg _ (by positivity)
      exact (M.public_charge _).trans (by
        simp only [serve, Nat.cast_mul, Nat.cast_ofNat]
        gcongr; exact r.qty_le)
  }

end

section

variable {D : Type}

structure Train (M : Market) (r : Request M.S D) where
  I : Type
  [finite : Fintype I]
  req : I → Request M.S D
  edge (i) : (req i).edge = r.edge
  width : ∑ i, (req i).width = r.width
  mark : ∑ i, (req i).mark ≤ r.mark
  block (i : I) : Block M (req i)

instance {D : Type} {M : Market} {r : Request M.S D} (T : Train M r) : Fintype T.I := T.finite

variable [Fintype D]

namespace Train

variable {M : Market} {r : Request M.S D} (T : Train M r)

def reserve : ℝ := ∑ i, (T.block i).reserve

lemma mass : ∑ i, (T.req i).mass ≤ r.mass := by
  change ∑ i, (qty (T.req i).width + (T.req i).mark) ≤ qty r.width + r.mark
  rw [Finset.sum_add_distrib, ← qty_sum, T.width]
  exact add_le_add le_rfl T.mark

structure Runs (N L H s : ℕ) : Prop where
  good (i) : (T.block i).Good N L H
  fits (i) : (T.block i).Fits s

variable {T} {N L H s : ℕ}

lemma Runs.length (h : T.Runs N L H s) : Fintype.card T.I ≤ r.mass := by
  apply le_trans _ T.mass
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => show 1 ≤ _ from (h.good i).pos)

end Train

def Ships (M : Market) (N L H s : ℕ) (r : Request M.S D) (z : ℝ) : Prop :=
  ∃ T : Train M r, T.Runs N L H s ∧ T.reserve ≤ z

namespace Ships

variable {M : Market} {N L H s : ℕ} {r : Request M.S D} {z : ℝ}

lemma mono (h : Ships M N L H s r z) {u} (e : z ≤ u) :
    Ships M N L H s r u :=
  let ⟨_, g, f⟩ := h; ⟨_, g, f.trans e⟩

lemma one {B : Block M r} (g : B.Good N L H) (f : B.Fits s) (e : B.reserve ≤ z) :
    Ships M N L H s r z :=
  ⟨⟨Unit, fun _ => r, fun _ => rfl, by simp, by simp, fun _ => B⟩,
    ⟨fun _ => g, fun _ => f⟩, by simpa [Train.reserve]⟩

lemma empty (hw : r.width = 0) (nn : 0 ≤ z) : Ships M N L H s r z :=
  ⟨⟨Empty, Empty.elim, fun i => i.elim, by simp [hw], by simp, fun i => i.elim⟩,
    ⟨fun i => Empty.elim i, fun i => Empty.elim i⟩, by simpa [Train.reserve]⟩

lemma sum {J : Type} [Fintype J] {b : J → Request M.S D} {u : J → ℝ}
    (h : ∀ j, Ships M N L H s (b j) (u j))
    (edge : ∀ j, (b j).edge = r.edge)
    (width : ∑ j, (b j).width = r.width)
    (mark : ∑ j, (b j).mark ≤ r.mark)
    (le : ∑ j, u j ≤ z) : Ships M N L H s r z := by
  choose T g f using h
  exact ⟨{
    I := Σ j, (T j).I
    req := fun p => (T p.1).req p.2
    edge := fun p => ((T p.1).edge p.2).trans (edge p.1)
    width := by simpa only [Fintype.sum_sigma, Train.width]
    mark := by rw [Fintype.sum_sigma]
               exact (Finset.sum_le_sum fun j _ => (T j).mark).trans mark
    block := fun p => (T p.1).block p.2
  }, ⟨fun p => (g p.1).good p.2, fun p => (g p.1).fits p.2⟩, by
    simp only [Train.reserve, Fintype.sum_sigma]
    exact (Finset.sum_le_sum fun j _ => f j).trans le⟩

lemma add {a b : Request M.S D} {u v : ℝ}
    (ha : Ships M N L H s a u)
    (hb : Ships M N L H s b v)
    (ea : a.edge = r.edge)
    (eb : b.edge = r.edge)
    (width : a.width + b.width = r.width)
    (mark : a.mark + b.mark ≤ r.mark)
    (le : u + v ≤ z) : Ships M N L H s r z :=
  sum (b := fun t : Bool => cond t a b) (u := fun t => cond t u v)
    (by rintro (_ | _) <;> assumption)
    (by rintro (_ | _) <;> assumption)
    (by simpa) (by simpa) (by simpa)

lemma scale (h : Ships M N L H s r z) (n : ℕ) :
    Ships M N L H s (r.scale n) (n * z) :=
  sum (fun _ : Fin n => h) (fun _ => rfl)
    (by simp [Request.scale]) (by simp [Request.scale]) (by simp)

end Ships

end

end Conjectures.Bsd.ShaFlatsIndstepV1.Stamp

/- Short dual tests, lattice approximation and exact binary expansion of a block. -/

namespace Conjectures.Bsd.ShaFlatsIndstepV1.Stamp

section

open ErhDzBsd.NumberTheory.Transcendence

variable {X I : Type} [Fintype I]

def Test [Fintype X] (h : ℕ) (w : I → X → ℚ) (g : X → ℚ) : Prop :=
  ∀ f : X → ℚ, (∀ x, Coeff h (f x)) → (∀ i, f ⬝ᵥ w i = 0) → f ⬝ᵥ g = 0

namespace Lattice

def lattice (h : ℕ) (w : I → X → ℚ) : Submodule ℤ (X → ℝ) := by
  refine ⟨⟨⟨{z | ∃ a : I → ℤ, ∀ x, ∃ b : ℤ, z x = ∑ i, a i * (w i x : ℝ) + 2 ^ h * b},
    ?_⟩, ⟨0, fun x => ⟨0, by simp⟩⟩⟩, ?_⟩
  · rintro y z ⟨a, p⟩ ⟨a', q⟩
    refine ⟨a + a', fun x => ?_⟩
    obtain ⟨b, e⟩ := p x
    obtain ⟨b', e'⟩ := q x
    exact ⟨b + b', by simp [e, e', add_mul, Finset.sum_add_distrib]; ring⟩
  · rintro n y ⟨a, p⟩
    refine ⟨fun i => n * a i, fun x => ?_⟩
    obtain ⟨b, e⟩ := p x
    exact ⟨n * b, by simp [e, mul_assoc, ← Finset.mul_sum]; ring⟩

variable {w : I → X → ℚ} {h : ℕ}

lemma single (x : X) : Pi.single x (2 ^ h) ∈ lattice h w :=
  ⟨0, fun i => ⟨if i = x then 1 else 0, by by_cases e : i = x <;> simp [e]⟩⟩

lemma basic (i : I) : (fun x => ↑(w i x)) ∈ lattice h w :=
  ⟨Pi.single i 1, fun x => ⟨0, by simp [Pi.single_apply]⟩⟩

variable {g : X → ℚ} {p q : ℕ}

lemma dual [Fintype X] (hx : Fintype.card X ≤ 2 ^ p) (hb : ∀ i x, Coeff q (w i x))
    (ht : Test h w g) (y : X → ℝ)
    (hy : ∀ x, |y x| ≤ (2 ^ (p + q + 1))⁻¹)
    (hyz : ∀ z ∈ lattice h w, ∃ n : ℤ, y ⬝ᵥ z = n) :
    y ⬝ᵥ (fun x => (g x : ℝ)) = 0 := by
  choose z hz using fun x => hyz _ (single x)
  simp only [dotProduct_single] at hz
  let f (x) := (z x : ℚ)
  have eqn (x) : 2 ^ h * y x = ↑(f x) := by rw [mul_comm, hz]; simp [f]
  have pair (t : X → ℚ) : 2 ^ h * (y ⬝ᵥ fun x => (t x : ℝ)) = ↑(f ⬝ᵥ t) := by
    simp [dotProduct, Finset.mul_sum, ← mul_assoc, eqn]
  apply (mul_eq_zero.mp (show (2 : ℝ) ^ h * _ = 0 from ?_)).resolve_left (by positivity)
  rw [pair, ht f, Rat.cast_zero]
  · intro x
    refine ⟨⟨_, rfl⟩, ?_⟩
    have le : |(f x : ℝ)| ≤ 2 ^ h := by
      rw [← eqn, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ h)]
      exact mul_le_of_le_one_right (by positivity)
        ((hy x).trans (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))))
    exact_mod_cast le
  · intro i
    obtain ⟨n, hn⟩ := hyz _ (basic i)
    have lt : |(n : ℝ)| < 1 := by
      rw [← hn, dotProduct]
      calc
        _ ≤ ∑ _x : X, ((2 : ℝ) ^ (p + q + 1))⁻¹ * 2 ^ q :=
          (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun x _ => by
            rw [abs_mul]; gcongr
            · exact hy x
            · exact_mod_cast (hb i x).bound)
        _ < 1 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_left_comm,
            inv_mul_lt_iff₀ (by positivity), mul_one]
          refine (mul_le_mul_of_nonneg_right (show (Fintype.card X : ℝ) ≤ 2 ^ p
            by exact_mod_cast hx) (by positivity)).trans_lt ?_
          rw [← pow_add]; exact pow_lt_pow_right₀ (by norm_num) (by omega)
    have zz : |n| < 1 := by exact_mod_cast lt
    apply Rat.cast_injective (α := ℝ)
    rw [← pair, hn, show n = 0 by rw [abs_lt] at zz; omega]; simp

lemma reduce (hb : ∀ i x, Coeff q (w i x)) {z : X → ℝ} (hz : z ∈ lattice h w) :
    ∃ (a : I → ℚ) (b : X → ℤ), (∀ i, Coeff h (a i)) ∧
      ∀ x, z x = ↑(∑ i, a i * w i x + 2 ^ h * b x : ℚ) := by
  obtain ⟨u, hu⟩ := hz
  choose b e using hu
  let a i := Int.emod (u i) (2 ^ h)
  let d i := u i / 2 ^ h
  choose v hv using fun i x => (hb i x).whole
  refine ⟨fun i => a i, fun x => b x + ∑ i, d i * v i x, ?_, ?_⟩
  · intro i
    refine ⟨⟨_, rfl⟩, ?_⟩
    have : |a i| ≤ 2 ^ h := by
      have hp : (0 : ℤ) < 2 ^ h := by positivity
      have ha : 0 ≤ a i := Int.emod_nonneg (u i) hp.ne'
      rw [abs_of_nonneg ha]
      exact (Int.emod_lt_of_pos (u i) hp).le
    change |(a i : ℚ)| ≤ _; exact_mod_cast this
  · intro x
    have eq (i) : u i = a i + 2 ^ h * d i := (Int.emod_add_mul_ediv ..).symm
    rw [e]
    simp only [eq, hv]; push_cast
    simp only [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring

lemma pow_coeff (d : ℕ) : Coeff d (2 ^ d) :=
  ⟨⟨2 ^ d, by simp⟩, by rw [abs_of_pos (by positivity : (0 : ℚ) < 2 ^ d)]⟩

lemma sub_coeff {x y} (hx : Coeff p x) (hy : Coeff p y) : Coeff (p + 1) (x - y) := by
  obtain ⟨a, rfl⟩ := hx.whole
  obtain ⟨b, rfl⟩ := hy.whole
  exact ⟨⟨a - b, by simp⟩, (abs_sub _ _).trans (by rw [pow_succ]; linarith [hx.bound, hy.bound])⟩

lemma transfer [Fintype X] {d : ℕ}
    (hx : Fintype.card X ≤ 2 ^ p) (hi : Fintype.card I ≤ 2 ^ p)
    (hg : ∀ x, Coeff 0 (g x))
    (hb : ∀ i x, Coeff q (w i x)) (ht : Test h w g)
    (hd : 3 * p + q + 1 ≤ d) :
    ∃ (lo up : X → ℚ) (a : I → ℚ),
      (∀ x, Coeff (3 * p + q + 1) (lo x)) ∧
      (∀ x, Coeff (d + h + 2) (up x)) ∧
      (∀ i, Coeff h (a i)) ∧
      ∀ x, lo x + 2 ^ h * up x + ∑ i, a i * w i x = 2 ^ d * g x := by
  let t : X → ℝ := (2 ^ d : ℝ) • (fun x => (g x : ℝ))
  let := Arith.TransferLaws.assemblyStep
  obtain ⟨z, hz, err⟩ := Arith.TransferLaws.real (lattice h w) t
    ((2 ^ (p + q + 1))⁻¹) (by positivity) (by
      intro y hy hyz
      exact ⟨0, by unfold t; rw [dotProduct_smul, dual hx hb ht y hy hyz]; norm_num⟩)
  obtain ⟨a, b, ha, e⟩ := reduce hb hz
  let sum (x) := ∑ i, a i * w i x
  have cs (x) : Coeff (d + h) (sum x) :=
    Coeff.sum (fun i => (ha i).mul (hb i x)) (by
      rw [Nat.card_eq_fintype_card]
      have : Nat.clog 2 (Fintype.card I) ≤ p := (Nat.clog_le_iff_le_pow (by decide)).mpr hi
      omega)
  have gt (x) : Coeff (d + h) (2 ^ d * g x) :=
    ((pow_coeff d).mul (hg x)).mono (by omega)
  let lo (x) := 2 ^ d * g x - (sum x + 2 ^ h * b x)
  have low (x) : Coeff (3 * p + q + 1) (lo x) := by
    constructor
    · obtain ⟨i, ei⟩ := (cs x).whole
      obtain ⟨j, ej⟩ := (gt x).whole
      exact ⟨j - (i + 2 ^ h * b x), by unfold lo; rw [ei, ej]; simp⟩
    have le : |(lo x : ℝ)| ≤ 2 ^ (3 * p + q + 1) := by
      have eq : ↑(lo x) = (t - z) x := by simp [lo, t, e, sum]
      rw [eq, ← Real.norm_eq_abs]
      refine (norm_le_pi_norm ..).trans ?_
      rw [norm_sub_rev]
      refine err.trans ?_
      rw [div_inv_eq_mul, show 3 * p + q + 1 = p * 2 + (p + q + 1) by omega,
        pow_add _ (p * 2), pow_mul]
      gcongr; exact_mod_cast hx
    exact_mod_cast le
  refine ⟨lo, fun x => b x, a, low, ?_, ha, fun x => by unfold lo sum; ring⟩
  intro x
  have bnd : Coeff (d + h + 2) (2 ^ h * b x) := by
    rw [show (2 : ℚ) ^ h * b x = (2 ^ d * g x - sum x) - lo x by unfold lo; ring]
    exact sub_coeff (sub_coeff (gt x) (cs x)) ((low x).mono (by omega))
  exact ⟨⟨_, rfl⟩, le_trans (by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℚ) < 2 ^ h)]
    exact le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ (by norm_num))) bnd.bound⟩

end Lattice

end

section

private lemma char (n : ℤ) (h : |n| ≤ 1) : ∃ s : SignType, (n : ℚ) = s := by
  rw [abs_le] at h
  obtain ⟨_, _⟩ := h
  interval_cases n
  · exact ⟨-1, by simp⟩
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩

lemma exists_digits {m : ℕ} {x : ℚ} (h : Coeff m x) :
    ∃ f : Fin (m + 1) → SignType, (∑ j, (2 : ℚ) ^ j.val * (f j : ℚ)) = x := by
  obtain ⟨n, rfl⟩ := h.whole
  have hn : |n| ≤ 2 ^ m := by exact_mod_cast h.bound
  clear h
  induction m generalizing n with
  | zero =>
    obtain ⟨s, e⟩ := char n (by simpa using hn)
    exact ⟨fun _ => s, by simp [e]⟩
  | succ m ih =>
    rw [pow_succ, abs_le] at hn
    obtain ⟨f, ef⟩ := ih (n := n / 2) (by rw [abs_le]; omega)
    obtain ⟨s, e⟩ := char (n % 2) (by rw [abs_le]; omega)
    refine ⟨Fin.cons s f, ?_⟩
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_succ,
      pow_zero, one_mul, pow_succ', mul_assoc, ← Finset.mul_sum, ef, ← e]
    exact_mod_cast Int.emod_add_mul_ediv n 2

private lemma ztwo {a b : ℤ} (h : a ≤ b) : (2 : ℚ) ^ a ≤ 2 ^ b :=
  zpow_right_mono₀ (by norm_num) h

private lemma zadd (a b : ℤ) : (2 : ℚ) ^ a * 2 ^ b = 2 ^ (a + b) :=
  (zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0) _ _).symm

private lemma lowAux {m ℓ : ℕ} (hm : 2 ≤ m) {x y : ℚ}
    (ht : |x + y| ≤ 1) (hx : |x| ≤ 2 ^ (-(ℓ : ℤ))) {c : ℤ} {f g : ℚ}
    (hf : |f| ≤ 2 ^ (c + ℓ)) (hg : |g| ≤ 2 ^ c) :
    |x * f + y * g| ≤ 2 ^ (c + m) := by
  have hx1 : |x| ≤ 1 := by
    simpa using hx.trans (ztwo (b := 0) (by omega))
  have hy : |y| ≤ 2 := by
    rw [abs_le] at ht hx1 ⊢
    constructor <;> linarith
  refine (abs_add_le ..).trans ?_
  rw [abs_mul, abs_mul]
  refine (add_le_add (mul_le_mul hx hf (abs_nonneg _) (by positivity))
    (mul_le_mul hy hg (abs_nonneg _) (by norm_num))).trans ?_
  rw [zadd, show -(ℓ : ℤ) + (c + ℓ) = c by omega, ← zadd, zpow_natCast]
  have : (2 : ℚ) ^ 2 ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) hm
  nlinarith [show 0 ≤ (2 : ℚ) ^ c by positivity]

variable {M : Market} {D : Type} {r : Request M.S D}

lemma balance_of_low {I J : Type} [Fintype I] [Fintype J] {m b L H : ℕ} (hm : 2 ≤ m)
    (l : I ⊕ J → Leaf M r) (x)
    (ht : (∑ i, (l i).ticket x) = ask x)
    (hl : |∑ i, (l (.inl i)).ticket x| ≤ 2 ^ (-↑(L * b) : ℤ))
    (hi : ∀ i, (l (.inl i)).lo = b)
    (hj : ∀ j, (l (.inr j)).lo = 0)
    (he : ∀ i, (↑(H * (l i).hi) : ℤ) - ↑(L * m) ≤ (l i).exponent) :
    BalanceV3 L H m (fun i => (l i).lo) (fun i => (l i).hi) (fun i => (l i).ticket x) where
  low f c hf := by
    rw [Fintype.sum_sum_type] at ht ⊢
    simp only [hi, hj, ← Finset.sum_mul]
    refine lowAux hm ?_ hl (hf _) (by simpa using hf 0)
    rw [ht]; simpa using (rs_coeff x).bound
  high := BalanceV3.high_of_ent (fun i =>
    (EntV3.power.mul (EntV3.whole ((l i).core_coeff x).whole)).mono (by simpa using he i))

lemma fallback_series [Fintype D] {m} (lo hi : ℕ) (e : ℤ) {t : Pins r.width → ℚ}
    (h : ∀ x, Coeff m (t x)) :
    ∃ l : Fin (m + 1) → Leaf M r,
      (∀ j, (l j).width = M.publicLen (2 * qty r.width) ∧
        (l j).lo = lo ∧ (l j).hi = hi ∧ e ≤ (l j).exponent) ∧
      ∀ x, (∑ j, (l j).ticket x) = 2 ^ e * t x := by
  choose f hf using fun x => exists_digits (h x)
  refine ⟨fun j => ⟨Term.fallback M r (fun x => f x j), e + j.val, lo, hi⟩,
    fun j => ⟨rfl, rfl, rfl, by simp⟩, fun x => ?_⟩
  simp [Leaf.ticket, Term.core_fallback, ← zadd, mul_assoc, ← Finset.mul_sum, hf]

lemma term_series {m} (e : ℤ) (T : Term M r) {a} (h : Coeff m a) :
    ∃ l : Fin (m + 1) → Leaf M r,
      (∀ j, (l j).width = T.width ∧ (l j).lo = 0 ∧ (l j).hi = 0 ∧ e ≤ (l j).exponent) ∧
      ∀ x, (∑ j, (l j).ticket x) = 2 ^ e * (a * T.core x) := by
  obtain ⟨f, hf⟩ := exists_digits h
  refine ⟨fun j => ⟨T.mul (f j), e + j.val, 0, 0⟩, fun j => ⟨rfl, rfl, rfl, by simp⟩, fun x => ?_⟩
  simp only [Leaf.ticket, Term.core_mul, ← zadd, zpow_natCast, ← hf,
    Finset.sum_mul, Finset.mul_sum, mul_assoc]

lemma abs_scaled {m d a : ℕ} (hd : m + a ≤ d)
    {x} (h : Coeff m x) :
    |(2 : ℚ) ^ (-(d : ℤ)) * x| ≤ 2 ^ (-(a : ℤ)) := by
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℚ) < 2 ^ (-(d : ℤ)))]
  refine (mul_le_mul_of_nonneg_left h.bound (by positivity)).trans ?_
  rw [← zpow_natCast, zadd]
  exact ztwo (by omega)

end

section

variable {M : Market} {D : Type} [Fintype D] {r : Request M.S D}

def Stencil (M : Market) (r : Request M.S D) (k n h : ℕ) (u : ℝ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (T : I → Term M r),
    Fintype.card I ≤ 2 ^ n ∧
    (∀ i, qty (T i).width ≤ k * r.mass ∧ M.markHom (T i).width ≤ r.mark ∧
      M.charge (T i).width ≤ u) ∧
    Test h (fun i => (T i).core) ask

def bump (M : Market) (k : ℕ) := k + 10 + 10 * M.overhead

variable {k n L H : ℕ} {u : ℝ}

private lemma add_headers (hn : n ≤ r.mass)
    (B : Block M r) (hl : B.len ≤ 4 * n)
    (hr : B.reserve = u + 4 * n * M.overhead) (hu : 0 ≤ u) (j : B.J)
    (h :
      (qty (B.leaf j).width ≤ k * r.mass ∧ M.markHom (B.leaf j).width ≤ r.mark ∧
        M.charge (B.leaf j).width ≤ u) ∨
      ((B.leaf j).width = M.publicLen (2 * qty r.width) ∧
        (B.leaf j).lo + (B.leaf j).hi = r.mass)) :
    qty (B.packed j) ≤ bump M k * r.mass ∧ M.markHom (B.packed j) ≤ r.mark ∧
      M.charge (B.packed j) ≤ B.reserve + bump M k *
        ((B.leaf j).lo + ((B.leaf j).hi : ℝ)) := by
  rw [Block.packed, qty_add, map_add, M.mark_public, add_zero, map_add, hr]
  have q := (M.public_qty B.len).trans (Nat.mul_le_mul_right _
    (hl.trans (Nat.mul_le_mul_left _ hn)))
  have c : M.charge (M.publicLen B.len) ≤ 4 * n * M.overhead :=
    (M.public_charge _).trans (by gcongr; exact_mod_cast hl)
  rcases h with ⟨w, m, a⟩ | ⟨e, s⟩
  · exact ⟨(add_le_add w q).trans (by unfold bump; nlinarith), m,
      le_add_of_le_of_nonneg (add_le_add a c) (by positivity)⟩
  · rw [e, M.mark_public, ← Nat.cast_add, s]
    have w := (M.public_qty (2 * qty r.width)).trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 r.qty_le))
    refine ⟨(add_le_add w q).trans (by unfold bump; nlinarith), Nat.zero_le _, ?_⟩
    have a : M.charge (M.publicLen (2 * qty r.width)) ≤ 2 * r.mass * M.overhead :=
      (M.public_charge _).trans (by push_cast; gcongr; exact r.qty_le)
    have lt : 2 * M.overhead ≤ bump M k := by unfold bump; omega
    rify at lt
    nlinarith

private lemma len_bound {t} {I} [Fintype I]
    (pos : 0 < n) (ht : t ≤ 2 ^ n) (hi : Fintype.card I ≤ 2 ^ n) :
    Nat.clog 2 (Fintype.card (Fin t ⊕ (Fin t ⊕ (I × Fin t)))) ≤ 4 * n := by
  rw [Nat.clog_le_iff_le_pow (by decide)]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  have hpow : 2 ≤ 2 ^ n := Nat.one_lt_two_pow (by omega)
  have hsq : 2 ^ n * 2 ^ n ≤ (2 ^ n : ℕ) ^ 2 := by rw [sq]
  rw [show 4 * n = n * 2 + n * 2 by omega, pow_add, pow_mul]
  have h2 : 2 ≤ (2 ^ n : ℕ) ^ 2 := by nlinarith
  nlinarith [Nat.mul_le_mul hi ht]

lemma Stencil.settle (pos : 0 < n) (hn : n ≤ r.mass) (hL : 0 < L)
    (hs : Stencil M r k n (H * r.mass) u) (hu : 0 ≤ u)
    (big : L * (bump M k * r.mass) + H * r.mass + 2 + 1 ≤ 2 ^ n) :
    ∃ B : Block M r, B.Good (bump M k) L H ∧ B.reserve = u + 4 * n * M.overhead := by
  obtain ⟨I, _, T, hi, widths, ht⟩ := hs
  let h := H * r.mass
  let m := bump M k * r.mass
  let d := L * m
  have m₀ : k * r.mass + 10 * r.mass ≤ m := by
    unfold m bump; rw [add_mul, add_mul]; omega
  have ml : r.mass ≤ m := by omega
  have hm : 2 ≤ m := by omega
  have le : 3 * (2 * r.mass) + k * r.mass + 1 + L * r.mass ≤ d := by
    have : 3 * (2 * r.mass) + k * r.mass + 1 ≤ m - r.mass := by omega
    have a := Nat.mul_le_mul_right (m - r.mass) hL
    rw [show Nat.succ 0 = 1 by rfl, one_mul, Nat.mul_sub] at a
    unfold d; omega
  obtain ⟨lo, up, a, hl, hu', ha, total⟩ := Lattice.transfer r.card_le
    (hi.trans (by gcongr ; omega)) rs_coeff
    (fun i x => ((T i).core_coeff x).mono (widths i).1) ht
    (show _ ≤ d by omega)
  let t := d + h + 2
  let e := -(d : ℤ)
  obtain ⟨l, s, p⟩ := fallback_series (M := M) (r := r) (m := t) r.mass 0 e
    (fun x => (hl x).mono (by unfold t; omega))
  obtain ⟨l', s', p'⟩ := fallback_series (M := M) (r := r) (m := t) 0 r.mass (e + h) hu'
  choose ls st pt using fun i =>
    term_series (m := t) e (T i) ((ha i).mono (by unfold t h; omega))
  let B : Block M r := {
    J := Fin (t + 1) ⊕ (Fin (t + 1) ⊕ (I × Fin (t + 1)))
    leaf := Sum.elim l (Sum.elim l' (fun ij => ls ij.1 ij.2))
    reserve := u + 4 * n * M.overhead
  }
  have all (x) : (∑ j, (B.leaf j).ticket x) = ask x := by
    simp only [B, Fintype.sum_sum_type, Fintype.sum_prod_type, Sum.elim_inl, Sum.elim_inr,
      p, p', pt, ← Finset.mul_sum]
    rw [zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0), zpow_natCast, mul_assoc, ← add_assoc,
      ← mul_add, ← mul_add, total, ← mul_assoc]
    simp [e]
  have len : B.len ≤ 4 * n := len_bound pos big hi
  have bd (j) := add_headers (k := k) hn B len rfl hu j (by
    rcases j with j | j | ⟨i, j⟩
    · exact .inr ⟨(s j).1, by simp [B, (s j).2.1, (s j).2.2.1]⟩
    · exact .inr ⟨(s' j).1, by simp [B, (s' j).2.1, (s' j).2.2.1]⟩
    · exact .inl (by simpa [B, (st i j).1] using widths i))
  refine ⟨B, ⟨pos.trans_le hn, all, fun x => ?_, fun j => (bd j).1,
    fun j => (bd j).2.1, fun j => (bd j).2.2⟩, rfl⟩
  apply balance_of_low (b := r.mass) hm B.leaf x (all x)
  · change |∑ i, (l i).ticket x| ≤ _
    rw [p]
    exact abs_scaled le (hl x)
  · exact fun i => (s i).2.1
  · rintro (j | ⟨i, j⟩)
    · exact (s' j).2.1
    · exact (st i j).2.1
  · rintro (j | j | ⟨i, j⟩)
    · simpa [B, (s j).2.2.1, e, d] using (s j).2.2.2
    · simp only [B, Sum.elim_inl, Sum.elim_inr, (s' j).2.2.1]
      rw [sub_eq_add_neg, add_comm]
      exact (s' j).2.2.2
    · simpa [B, (st i j).2.2.1, e, d] using (st i j).2.2.2

end

end Conjectures.Bsd.ShaFlatsIndstepV1.Stamp

/- Tensor prices and the purchase of a finite palette of realizations. -/

namespace Conjectures.Bsd.ShaFlatsIndstepV1.Stamp

section

open ErhDzBsd.NumberTheory.Transcendence Tensor Schanuel TensorPrice

variable {S D : Type} [Fintype D]

def kit (e : D → Bool → S) (q : D → ℕ) : Raw ℚ S :=
  Raw.of (rim e q) ask

def edge (e : Bool → S) : Obj ℚ S :=
  (Raw.edge ℚ (e false) (e true) (Fin 2)).obj

def bundle (e : D → Bool → S) (q : D → ℕ) :=
  ∏ i, edge (e i) ^ q i

lemma edge_pow (e : Bool → S) (n : ℕ) :
    edge e ^ n = (Raw.edge ℚ (e false) (e true) (Bits n)).obj := by
  rw [edge, Raw.edge_pow]
  exact Raw.edge_equiv _ _ _ (Fintype.equivOfCardEq (by simp [Bits]))

variable (e : D → Bool → S) (q : D → ℕ)

lemma kit_obj : (kit e q).obj = bundle e q := by
  simp only [bundle, edge_pow]
  rw [← Raw.pi_obj, Raw.obj_eq]
  let f : Pins q ≃ (∀ i, Bits (q i) × Bits (q i)) := {
    toFun x i := (x i false, x i true)
    invFun x i t := if t then (x i).2 else (x i).1
    left_inv x := by ext i t; cases t <;> rfl
    right_inv x := rfl
  }
  refine .inl ⟨f, fun _ _ _ h i => ⟨h i false, h i true⟩, fun x => ?_⟩
  change ask x = ∏ i, Tensor.wire (Bits (q i)) ℚ (x i false, x i true)
  simp only [ask, Tensor.wire]
  split
  case isTrue h => simp [h]
  case isFalse h =>
    obtain ⟨i, hi⟩ := not_forall.mp h
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])).symm

lemma bundle_zero : bundle e 0 = 1 := by simp [bundle]

lemma bundle_add (q') : bundle e (q + q') = bundle e q * bundle e q' := by
  simp [bundle, pow_add, Finset.prod_mul_distrib]

lemma bundle_smul (n : ℕ) : bundle e (n • q) = (bundle e q) ^ n := by
  simp [bundle, pow_mul', Finset.prod_pow]

lemma bundle_ne : bundle e q ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ _ => pow_ne_zero _ (Raw.edge_ne _ _ _ _)

def tariff (p : Price ℚ S) (e : D → Bool → S) (q : D → ℕ) :=
  ∑ i, q i * distOn p (e i)

variable (p : Price ℚ S)

lemma bundle_price : p (bundle e q) = tariff p e q := by
  rw [bundle, p.prod _ (fun i => edge (e i) ^ q i) (fun _ _ => pow_ne_zero _ (Raw.edge_ne _ _ _ _))]
  simp only [Price.pow]; rfl

lemma tariff_zero : tariff p e 0 = 0 := by simp [tariff]

lemma tariff_add (q') : tariff p e (q + q') = tariff p e q + tariff p e q' := by
  simp [tariff, add_mul, Finset.sum_add_distrib]

lemma tariff_single [DecidableEq D] (i : D) (n : ℕ) :
    tariff p e (Pi.single i n) = n * distOn p (e i) := by
  simp [tariff, Pi.single_apply]

lemma tariff_bound {u} (h : ∀ i, distOn p (e i) ≤ u) :
    tariff p e q ≤ qty q * u := by
  rw [qty, Nat.cast_sum, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (Nat.cast_nonneg _)

lemma tariff_scale (c h) : tariff (p.scale c h) e q = c * tariff p e q := by
  simp [tariff, distOn, mul_left_comm _ c, ← Finset.mul_sum]

lemma tariff_many {q' : D → ℕ} {n : ℕ} (h : ∀ i, n * q i ≤ q' i) :
    n * tariff p e q ≤ tariff p e q' := by
  unfold tariff; rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => by
    rw [← mul_assoc, ← Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h i) (p.d_nonneg ..)

end

section

open ErhDzBsd.NumberTheory.Transcendence Schanuel TensorPrice

namespace Market

variable (M : Market) {D : Type} [Fintype D]

def Capped (p : Price ℚ M.S) : Prop :=
  ∀ a, 0 < M.cost a → distOn p (M.edge a) ≤ M.cost a

def Cents (p : Price ℚ M.S) (y : ℝ) : Prop :=
  ∀ a, M.cost a = 0 → distOn p (M.edge a) ≤ y

lemma quote (r : Request M.S D) (z) : Quote M r z ↔
    0 ≤ z ∧ ∀ p y, 0 ≤ y → M.Capped p → M.Cents p y →
      tariff p r.edge r.width ≤ z + r.mark * y := Iff.rfl

def minimum (r : Request M.S D) : ℝ := sInf {z | Quote M r z}

lemma minimum_le {r : Request M.S D} {z} (h : Quote M r z) : M.minimum r ≤ z :=
  csInf_le (s := {z | Quote M r z}) ⟨0, fun _ hz => hz.1⟩ h

def Limit (d : ℕ) : Prop :=
  ∀ p, M.Capped p → ∀ s t, p.d s t ≤ d

variable {M} {d : ℕ}

namespace Limit

lemma cents (h : M.Limit d) {p} (hp : M.Capped p) :
    M.Cents p d := fun _ _ => h p hp _ _

lemma quote_bound (h : M.Limit d) (r : Request M.S D) :
    Quote M r (r.mass * (d : ℝ)) := by
  refine ⟨by positivity, fun p y hy hp _ =>
    le_add_of_le_of_nonneg ?_ (by positivity)⟩
  exact (tariff_bound r.edge r.width p (fun _ => h p hp _ _)).trans
    (by gcongr; exact r.qty_le)

lemma quotes (h : M.Limit d) (r : Request M.S D) : Quote M r (M.minimum r) := by
  have ne : {z | Quote M r z}.Nonempty := ⟨_, h.quote_bound r⟩
  exact ⟨le_csInf ne (fun _ hz => hz.1), fun p y hy hp g =>
    sub_le_iff_le_add.mp (le_csInf ne fun _ hz =>
      sub_le_iff_le_add.mpr (hz.2 p y hy hp g))⟩

lemma copies (h : M.Limit d) {r b : Request M.S D} {n : ℕ}
    (he : b.edge = r.edge) (hw : ∀ i, n * b.width i ≤ r.width i)
    (hm : r.mark ≤ n * b.mark + n) :
    n * M.minimum b ≤ M.minimum r + n * d := by
  have hr := h.quotes r
  have nn := hr.1
  obtain rfl | hn := Nat.eq_zero_or_pos n
  · simpa
  rw [mul_comm (n : ℝ), ← le_div_iff₀ (by positivity)]
  apply minimum_le
  refine ⟨by positivity, fun p y hy hp g => ?_⟩
  let z := min y (d : ℝ)
  have hz : 0 ≤ z := le_min hy (by positivity)
  rw [← sub_le_iff_le_add, le_div_iff₀ (by positivity), mul_comm _ (n : ℝ), mul_sub,
    sub_le_iff_le_add]
  change n * tariff p b.edge b.width ≤ _
  rw [he]
  refine (tariff_many _ _ p hw).trans ?_
  refine (hr.2 p z hz hp (fun a ha => le_min (g a ha) (h p hp _ _))).trans ?_
  rify at hm
  rw [add_assoc]
  refine add_le_add le_rfl ((mul_le_mul_of_nonneg_right hm hz).trans ?_)
  rw [add_mul, add_comm, mul_assoc]
  gcongr
  · exact min_le_right ..
  · exact min_le_left ..

lemma zero (h : M.Limit d) (p : Price ℚ M.S)
    (hp : ∀ a, M.Live a → distOn p (M.edge a) ≤ 0)
    (s t) : p.d s t ≤ 0 := by
  by_contra! pos
  let c := (d + 1 : ℝ) / p.d s t
  have hc : 0 ≤ c := by unfold c; positivity
  have g : c * p.d s t ≤ d := h (p.scale c hc)
    (fun a ha => (mul_nonpos_of_nonneg_of_nonpos hc (hp a ha)).trans (M.costs_nn _)) s t
  rw [div_mul_cancel₀ _ pos.ne'] at g
  linarith

end Limit

variable (M)

lemma limit_exists (law : Laws) : ∃ d, M.Limit d := by
  let : Laws := law
  have wl (p : Price ℚ M.S) := (Laws.wirelaws (algebraMap ℚ ℂ) p).toIsPseudo
  let r (s t) := ∃ d : ℝ, ∀ p, M.Capped p → p.d s t ≤ d
  have all (s t) : r s t := by
    refine M.connected (r s) (fun a ha => ?_) s t ⟨0, fun p _ => ((wl p).self _).le⟩
    constructor <;> rintro ⟨d, g⟩
    · exact ⟨_, fun p hp => ((wl p).triangle ..).trans
        (add_le_add (g p hp) (hp a ha))⟩
    · exact ⟨_, fun p hp => ((wl p).triangle ..).trans
        (add_le_add (g p hp) (((wl p).comm ..).le.trans (hp a ha)))⟩
  choose c hc using fun i : M.S × M.S => all i.1 i.2
  obtain ⟨d, g⟩ := (Set.finite_range c).bddAbove
  exact ⟨⌈d⌉₊, fun p hp s t => (hc (s, t) p hp).trans
    ((g (Set.mem_range_self _)).trans (Nat.le_ceil d))⟩

end Market

end

section

open ErhDzBsd.NumberTheory.Transcendence Schanuel TensorPrice
open Filter

namespace Market

variable (M : Market)

structure Allow (k z : ℕ) (u : ℝ) (q : M.A → ℕ) : Prop where
  qty : qty q ≤ k
  mark : M.markHom q ≤ z
  charge : M.charge q ≤ u

def tray (k z : ℕ) (u : ℝ) :=
  bundle M.edge '' {q | M.Allow k z u q}

variable {M} {k z n : ℕ} {u : ℝ}

lemma Allow_zero (hn : 0 ≤ u) : M.Allow k z u 0 :=
  ⟨by rw [qty_zero]; exact Nat.zero_le _, by simp, by simpa⟩

lemma Allow.add {k' z' u' q q'} (h : M.Allow k z u q) (g : M.Allow k' z' u' q') :
    M.Allow (k + k') (z + z') (u + u') (q + q') :=
  ⟨by rw [qty_add]; exact add_le_add h.qty g.qty,
    by rw [map_add]; exact add_le_add h.mark g.mark,
    by rw [map_add]; exact add_le_add h.charge g.charge⟩

lemma tray_finite : (M.tray k z u).Finite := by
  apply Set.Finite.image
  exact (Set.Finite.pi (fun _ : M.A => Set.finite_Iic k)).subset (fun q h a _ =>
    (le_qty q a).trans h.qty)

open scoped Pointwise in
lemma tray_pow :
    (M.tray k z u) ^ n ⊆ M.tray (n * k) (n * z) (n * u) := by
  induction n with
  | zero =>
    rw [pow_zero]
    rintro _ rfl
    exact ⟨0, Allow_zero (by simp), bundle_zero _⟩
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul, Nat.succ_mul, Nat.cast_succ, add_mul, one_mul]
    rintro _ ⟨x, h, _, ⟨q, g, rfl⟩, rfl⟩
    obtain ⟨r, t, rfl⟩ := ih h
    exact ⟨_, t.add g, bundle_add ..⟩

lemma marked_supply (p : Price ℚ M.S) (z : ℕ) :
    ∃ (y : ℝ) (q : M.A → ℕ), 0 ≤ y ∧ M.Cents p y ∧
      M.Allow z z 0 q ∧ tariff p M.edge q = z * y := by
  let A := Finset.univ.filter (fun a => M.cost a = 0)
  by_cases h : A.Nonempty
  · obtain ⟨a, ha, le⟩ := Finset.exists_max_image A (fun a => distOn p (M.edge a)) h
    have ha0 : M.cost a = 0 := by simpa [A] using ha
    exact ⟨_, Pi.single a z, p.d_nonneg _ _, fun b hb => le b (by simpa [A]),
      ⟨(qty_single ..).le, by rw [mark_single, ite_eq_left ha0],
        by simp [charge_single, ha0]⟩, tariff_single ..⟩
  · exact ⟨0, 0, le_rfl, fun a ha => (h ⟨a, by simpa [A]⟩).elim,
      Allow_zero le_rfl, by simp [tariff_zero]⟩

structure Cushion (M : Market) (k : ℕ) : Prop where
  base : 2 ≤ k
  limit : ∃ d, M.Limit d ∧ ∀ a, M.Live a → d ≤ ((k : ℝ) - 2) * M.cost a
  round : ∀ a, (M.cost a : ℝ) ≤ k

lemma cushion_exists (M : Market) (law : Laws) : ∃ k, M.Cushion k := by
  obtain ⟨d, h⟩ := M.limit_exists law
  have e (x : ℝ) : ∀ᶠ k : ℕ in atTop, x ≤ k :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  obtain ⟨k, hk, h1, h2⟩ := ((eventually_ge_atTop 2).and
    ((eventually_all.mpr (fun a => e (d / (M.cost a : ℝ) + 2))).and
      (eventually_all.mpr (fun a => e (M.cost a))))).exists
  refine ⟨k, hk, ⟨d, h, fun a ha => ?_⟩, h2⟩
  have ha' : 0 < (M.cost a : ℝ) := by exact_mod_cast (show 0 < M.cost a from ha)
  exact (div_le_iff₀ ha').mp (le_sub_iff_add_le.mpr (h1 a))

variable {D : Type} [Fintype D]
    {r : Request M.S D}

lemma Cushion.nn (h : M.Cushion k) (r : Request M.S D) :
    0 ≤ M.minimum r :=
  let ⟨_, g, _⟩ := h.limit
  (g.quotes r).1

lemma Cushion.touch (h : M.Cushion k) (hr : 0 < r.mass) (p : Price ℚ M.S)
    (hp : M.Capped p) {a} (ha : M.Live a) (sat : distOn p (M.edge a) = M.cost a) :
    ∃ q, M.Allow (k * r.mass) r.mark (M.minimum r + k) q ∧
      tariff p r.edge r.width ≤ tariff p M.edge q := by
  obtain ⟨d, g, c⟩ := h.limit
  let m := ⌈M.minimum r / M.cost a⌉₊
  have ha' : 0 < (M.cost a : ℝ) := by exact_mod_cast (show 0 < M.cost a from ha)
  have mle := Nat.ceil_lt_add_one (div_nonneg (h.nn r) ha'.le)
  change (m : ℝ) < _ at mle
  have bill : (m : ℝ) * M.cost a ≤ M.minimum r + k := by
    have j := (lt_div_iff₀ ha').mp (sub_lt_iff_lt_add.mpr mle)
    linarith [h.round a]
  have sale : M.minimum r ≤ (m : ℝ) * M.cost a := (div_le_iff₀ ha').mp (Nat.le_ceil _)
  obtain ⟨y, q, hy, cp, gq, eq⟩ := marked_supply p r.mark
  refine ⟨Pi.single a m + q, ⟨?_, ?_, ?_⟩, ?_⟩
  · have t : M.minimum r / M.cost a ≤ r.mass * ((k : ℝ) - 2) :=
      (div_le_iff₀ ha').mpr ((M.minimum_le (g.quote_bound r)).trans
        (by rw [mul_assoc]; gcongr; exact c a ha))
    rw [qty_add, qty_single]
    have := gq.qty.trans r.mark_le
    have hr' : 1 ≤ (r.mass : ℝ) := by exact_mod_cast hr
    rify at this ⊢
    linarith
  · rw [map_add, mark_single, ite_eq_right (ne_of_gt ha), zero_add]
    exact gq.mark
  · rw [map_add, charge_single]
    exact (add_le_of_nonpos_right gq.charge).trans bill
  · rw [tariff_add, eq, tariff_single, sat]
    exact ((g.quotes r).2 p y hy hp cp).trans (add_le_add sale le_rfl)

lemma Cushion.compete (h : M.Cushion k) (hr : 0 < r.mass) (p : Price ℚ M.S) :
    ∃ q, M.Allow (k * r.mass) r.mark (M.minimum r + k) q ∧
      tariff p r.edge r.width ≤ tariff p M.edge q := by
  by_cases hp : ∀ a, M.Live a → distOn p (M.edge a) ≤ 0
  · obtain ⟨_, g, _⟩ := h.limit
    refine ⟨0, Allow_zero (add_nonneg (h.nn r) (by positivity)), ?_⟩
    simpa [tariff_zero] using (tariff_bound _ r.width p (fun i => g.zero p hp
      (r.edge i false) (r.edge i true)))
  push Not at hp
  obtain ⟨x, hx, dx⟩ := hp
  have pos (a) (ha : M.Live a) : 0 < (M.cost a : ℝ) := by
    exact_mod_cast (show 0 < M.cost a from ha)
  let A := Finset.univ.filter M.Live
  let f (a) := distOn p (M.edge a) / M.cost a
  have xp : 0 < f x := div_pos dx (pos x hx)
  have xm : x ∈ A := by simpa [A]
  obtain ⟨a, ha, le⟩ := Finset.exists_max_image A f ⟨x, xm⟩
  have al : M.Live a := by simpa [A] using ha
  have ap := xp.trans_le (le x xm)
  let q := p.scale (f a)⁻¹ (by positivity)
  have cap : M.Capped q := by
    intro b hb
    exact (inv_mul_le_iff₀ ap).mpr
      ((div_le_iff₀ (pos b hb)).mp (le b (by simpa [A, Live])))
  have sat : distOn q (M.edge a) = M.cost a := by
    change (f a)⁻¹ * distOn p (M.edge a) = _
    rw [inv_mul_eq_iff_eq_mul₀ ap.ne']; unfold f; rw [div_mul_cancel₀ _ (pos a al).ne']
  obtain ⟨y, g, le⟩ := h.touch hr q cap al sat
  rw [tariff_scale, tariff_scale] at le
  exact ⟨y, g, le_of_mul_le_mul_left le (by positivity)⟩

lemma Cushion.buy (law : Laws) (h : M.Cushion k) (hr : 0 < r.mass) :
    AsymptoticSpan (bundle r.edge r.width) (M.tray (k * r.mass) r.mark (M.minimum r + k)) := by
  let : Laws := law
  refine buy_of_prices _ _ tray_finite
    ⟨_, ⟨0, Allow_zero (add_nonneg (h.nn r) (by positivity)), rfl⟩, bundle_ne _ _⟩ ?_
  intro p
  obtain ⟨q, g, le⟩ := h.compete hr p
  exact ⟨_, ⟨_, g, rfl⟩, by rwa [bundle_price, bundle_price]⟩

end Market

end

section

open ErhDzBsd.NumberTheory.Transcendence Tensor Schanuel TensorPrice

variable {D : Type} [Fintype D]

def showPins {q : D → ℕ} (y : Stock q) : Pins q := fun i _ => y i

lemma sum_show {q : D → ℕ} (f : Pins q → ℚ) :
    (∑ y, f (showPins y)) = ∑ x, ask x * f x :=
  Fintype.sum_of_injective showPins
    (fun _ _ h => funext fun i => congrFun (congrFun h i) false) _ _
    (fun x hx => by
      rw [ask, ite_eq_right, zero_mul]
      exact fun h => hx ⟨fun i => x i false,
        funext fun i => funext (fun | false => rfl | true => h i)⟩)
    (by simp [ask, showPins])

def Display (M : Market) (q : M.A → ℕ) (P : Set ℚ) (r : Raw ℚ M.S) : Prop :=
  ∃ (c : ℚ) (f : M.S → r.X → Stock q → ℚ),
    (∀ s x y, f s x y ∈ P) ∧
    (∀ s x x' y y', r.lay.rel s x x' → M.Sees s y y' → f s x y = f s x' y') ∧
    ∀ x, r.val x = c * ∑ y, ∏ s, f s x y

namespace Display

variable {M : Market} {q q' : M.A → ℕ} {P P' : Set ℚ} {r t : Raw ℚ M.S}

lemma exists_of_res (h : (bundle M.edge q).Res r.obj) :
    ∃ P, P.Finite ∧ Display M q P r := by
  rw [← kit_obj, Obj.res_obj] at h
  change (rim M.edge q).Res ask r.lay r.val at h
  rw [Layout.res_iff] at h
  obtain ⟨g, ⟨u, c, h, hc, eh⟩, eg⟩ := h
  let f s x y := if s ∈ u then h s (showPins y, x) else 1
  refine ⟨Set.range (fun p : M.S × r.X × Stock q => f p.1 p.2.1 p.2.2),
    Set.finite_range _, c, f, fun s x y => ⟨(s, x, y), rfl⟩, ?_, ?_⟩
  · intro s x x' y y' hx hy
    dsimp only [f]
    split
    · exact hc _ _ _ ⟨fun a t e => hy a ⟨t, e.symm⟩, hx⟩
    · rfl
  · intro x
    rw [eg, ← sum_show (fun z => g (z, x)), Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by simp [eh, f, Finset.prod_ite_mem]

lemma mono (h : Display M q P r) (le : P ⊆ P') : Display M q P' r :=
  let ⟨c, f, m, g, e⟩ := h
  ⟨c, f, fun _ _ _ => le (m ..), g, e⟩

lemma iso (h : Display M q P r) (g : t.Iso r) : Display M q P t :=
  let ⟨s, a, b⟩ := g
  let ⟨c, f, m, i, e⟩ := h
  ⟨c, fun p x => f p (s x), fun _ _ _ => m ..,
   fun _ _ _ _ _ k => i _ _ _ _ _ (a _ k), fun x => (b x).trans (e _)⟩

open scoped Pointwise

lemma one : Display M 0 1 (Raw.one ℚ M.S) := by
  have : Unique (Stock (0 : M.A → ℕ)) :=
    Fintype.card_eq_one_iff_nonempty_unique.mp (by rw [stock_card, qty_zero, pow_zero]) |>.some
  exact ⟨1, fun _ _ _ => 1, fun _ _ _ => rfl, fun _ _ _ _ _ _ _ => rfl,
    fun _ => by change (1 : ℚ) = _; simp⟩

lemma mul (h : Display M q P r) (j : Display M q' P' t) :
    Display M (q + q') (P * P') (r.prod t) := by
  let a i : Bits ((q + q') i) ≃ Bits (q i) × Bits (q' i) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_prod, bits_card, bits_card, bits_card,
      Pi.add_apply, pow_add])
  let s : Stock (q + q') ≃ Stock q × Stock q' :=
    (Equiv.piCongrRight a).trans (Equiv.arrowProdEquivProdArrow ..)
  obtain ⟨c, f, m, h, e⟩ := h
  obtain ⟨c', f', m', h', e'⟩ := j
  refine ⟨c * c', fun p x y => f p x.1 (s y).1 * f' p x.2 (s y).2,
    fun _ _ _ => Set.mul_mem_mul (m ..) (m' ..),
    fun p x x' y y' hx hy =>
      congrArg₂ (· * ·)
        (h _ _ _ _ _ hx.1 (fun i k => congrArg (fun z => (a i z).1) (hy i k)))
        (h' _ _ _ _ _ hx.2 (fun i k => congrArg (fun z => (a i z).2) (hy i k))), ?_⟩
  rintro ⟨x, x'⟩
  change r.val x * t.val x' = _
  rw [e, e', mul_mul_mul_comm, Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  refine congrArg _ (Fintype.sum_equiv s _ _ ?_).symm
  simp [Finset.prod_mul_distrib]

end Display

def CaseOK (M : Market) (k z : ℕ) (u : ℝ) (P : Set ℚ) (a : Obj ℚ M.S) : Prop :=
  ∃ (q : M.A → ℕ) (r : Raw ℚ M.S), r.obj = a ∧ M.Allow k z u q ∧ Display M q P r

namespace CaseOK
variable {M : Market} {k z n : ℕ} {u : ℝ}

lemma seed {a} (h : (n, a) ∈ Packets (M.tray k z u)) :
    ∃ P, P.Finite ∧ CaseOK M (n * k) (n * z) (n * u) P a := by
  obtain ⟨r, rfl⟩ := a.exists_rep
  obtain ⟨b, t, g⟩ := h
  obtain ⟨q, hq, rfl⟩ := Market.tray_pow t
  obtain ⟨P, hP, h⟩ := Display.exists_of_res g
  exact ⟨P, hP, q, r, rfl, hq, h⟩

open scoped Pointwise

lemma palette {A : Alpha ℚ M.S} (hA : A.Finite)
    (h : A ⊆ Packets (M.tray k z u)) :
    ∃ P : Set ℚ, P.Finite ∧ ∀ n, ∀ a ∈ Words A n,
      CaseOK M (n * k) (n * z) (n * u) (P ^ n) a := by
  choose f hf g using fun i : A =>
    seed (n := i.val.1) (a := i.val.2) (h i.prop)
  let P := insert 1 (⋃ i, f i)
  have : Finite A := hA
  refine ⟨P, (Set.finite_iUnion hf).insert _, fun n a ha => ?_⟩
  refine word_induction (p := fun n a => CaseOK M (n * k) (n * z) (n * u) (P ^ n) a)
    ha ?_ ?_ ?_
  · rw [zero_mul, zero_mul, Nat.cast_zero, zero_mul, pow_zero]
    exact ⟨0, _, rfl, Market.Allow_zero le_rfl, Display.one⟩
  · intro m a hm ha
    let i : A := ⟨(m, a), ha⟩
    obtain ⟨q, r, e, b, d⟩ := g i
    have le : f i ⊆ P := (Set.subset_iUnion _ i).trans (Set.subset_insert ..)
    have le' := Set.pow_subset_pow_right (show 1 ∈ P from Set.mem_insert ..) hm
    rw [pow_one] at le'
    exact ⟨q, r, e, b, d.mono (le.trans le')⟩
  · intro m x n y hx hy
    rw [add_mul, add_mul, Nat.cast_add, add_mul, pow_add]
    obtain ⟨p, r, rfl, g, h⟩ := hx
    obtain ⟨q, t, rfl, v, j⟩ := hy
    exact ⟨_, _, rfl, g.add v, h.mul j⟩

end CaseOK

end

end Conjectures.Bsd.ShaFlatsIndstepV1.Stamp

/- Bounded blocks at a uniform rate and the split into a main part and a remainder. -/

namespace Conjectures.Bsd.ShaFlatsIndstepV1.Stamp

section

open ErhDzBsd.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open Filter

variable {M : Market} {D : Type} [Fintype D] {r : Request M.S D}

lemma tiny {n : ℕ} {x : ℚ} (h : Coeff n x) : ShortEntry n x := by
  obtain ⟨a, rfl⟩ := h.whole
  intro _
  refine ⟨isIntegral_intCast _, fun σ => ?_⟩
  rw [map_intCast, Complex.norm_intCast, Real.rpow_natCast]
  exact_mod_cast h.bound

lemma CaseOK.tint {k z : ℕ} {u : ℝ} {P : Set ℚ} [Finite P]
    {w : Pins r.width → ℚ}
    (h : CaseOK M k z u P (Raw.of r.layout w).obj) :
    ∃ T : (M.S → P) → Term M r,
      (∀ j, M.Allow k z u (T j).width) ∧
      ∀ y : Pins r.width → ℚ, (∀ j, y ⬝ᵥ (T j).core = 0) → y ⬝ᵥ w = 0 := by
  let := Fintype.ofFinite P
  obtain ⟨q, t, e, b, d⟩ := h
  rcases Raw.obj_eq.mp e.symm with iso | zz
  swap
  · exact ⟨fun _ => ⟨q, fun _ _ _ => 0, fun _ _ _ _ _ _ _ => rfl⟩, fun _ => b,
      fun y _ => by rw [show w = 0 from zz.1, dotProduct_zero]⟩
  obtain ⟨c, f, fmem, locality, E⟩ := d.iso iso
  let T (j : M.S → P) : Term M r := {
    width := q
    sign s x y := if (j s).val = f s x y then 1 else 0
    local_sign s _ _ _ _ hx hy := by rw [locality _ _ _ _ _ hx hy]
  }
  let g (j : M.S → P) := ∏ s, (j s).val
  have series (x) : w x = c * ∑ j, g j * (T j).core x := by
    refine (E x).trans (congrArg _ ?_)
    simp only [T, Term.core, Finset.mul_sum]
    change _ = ∑ j : M.S → P, ∑ i : Stock q, g j * ∏ s,
      ((if (j s).val = f s x i then 1 else 0 : SignType) : ℚ)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    let j₀ (s) : P := ⟨_, fmem s x y⟩
    rw [Fintype.sum_eq_single j₀]
    · simp [g, j₀]
    · intro j ne
      obtain ⟨s, hs⟩ := Function.ne_iff.mp ne
      rw [Finset.prod_eq_zero (Finset.mem_univ s), mul_zero]
      have : (j s).val ≠ f s x y := fun e => hs (Subtype.ext e)
      simp [this]
  refine ⟨T, fun _ => b, fun y hy => ?_⟩
  have eq : w = c • ∑ j, g j • (T j).core := by
    ext; simp [series]
  simp [eq, dotProduct_smul, dotProduct_sum, hy]

open scoped Pointwise

lemma count_palette {P : Set ℚ} (h : P.Finite) (n : ℕ) :
    (P ^ n).Finite ∧ Nat.card ↥(P ^ n) ≤ (n + 1) ^ Nat.card P := by
  let : Fintype P := h.fintype
  have all m (x : ℚ) (hx : x ∈ P ^ m) :
      ∃ f : P → ℕ, (∀ i, f i ≤ m) ∧ (∏ i : P, i.val ^ f i) = x := by
    induction m generalizing x with
    | zero =>
      rw [pow_zero] at hx
      have : x = 1 := hx
      exact ⟨0, fun _ => Nat.le_refl _, by simp [this]⟩
    | succ m ih =>
      rw [pow_succ] at hx
      obtain ⟨x, hx, y, hy, rfl⟩ := hx
      let i : P := ⟨y, hy⟩
      obtain ⟨f, b, e⟩ := ih x hx
      refine ⟨fun j => f j + if j = i then 1 else 0, fun j =>
        Nat.add_le_add (b j) (by split <;> simp), ?_⟩
      simp only [pow_add, Finset.prod_mul_distrib, e]; simp [pow_ite, i]
  choose f b e using fun x : ↥(P ^ n) => all n _ x.prop
  let g x i : Fin (n + 1) := ⟨f x i, Nat.lt_succ_of_le (b x i)⟩
  let j (c : P → Fin (n + 1)) := ∏ i : P, i.val ^ (c i).val
  have inj : Function.Injective g := fun _ _ h => Subtype.ext
    ((e _).symm.trans ((congrArg j h).trans (e _)))
  refine ⟨Finite.of_injective g inj, (Nat.card_le_card_of_injective g inj).trans ?_⟩
  rw [Nat.card_fun, Nat.card_eq_fintype_card (α := Fin _), Fintype.card_fin]

lemma grow (K d : ℕ) :
    ∀ᶠ n : ℕ in atTop, K * (n + 1) ^ d ≤ 2 ^ n := by
  let c : ℝ := 2 * K
  have t := (tendsto_pow_const_div_const_pow_of_one_lt d (by norm_num : (1 : ℝ) < 2)).const_mul c
  rw [mul_zero] at t
  filter_upwards [(tendsto_add_atTop_nat 1).eventually
    (t.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)))] with n h
  dsimp [c] at h
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity), pow_succ] at h
  exact_mod_cast (show (K : ℝ) * (↑(n + 1) : ℝ) ^ d ≤ 2 ^ n by linarith)

end

section

open ErhDzBsd.NumberTheory.Transcendence Schanuel TensorPrice
open Filter

variable {M : Market} {D : Type} [Fintype D] {r : Request M.S D}

lemma stencil_of_tests {k n h : ℕ} {u : ℝ} {P : Set ℚ} {A : Set (Obj ℚ M.S)}
    (hp : P.Finite)
    (hall : ∀ w ∈ A, CaseOK M (k * r.mass) r.mark u P w)
    (small : (Nat.card (M.S → P)) ^ 2 ≤ 2 ^ n)
    (ht : Tests A h (n / 2) r.layout ask) :
    Stencil M r k n h u := by
  let := hp.fintype
  obtain ⟨W, hw, g, d⟩ := ht
  choose T hT hy using fun i : W =>
    CaseOK.tint (r := r) (hall _ (g i.val i.prop))
  refine ⟨W × (M.S → P), inferInstance, Function.uncurry T, ?_,
    fun j => ⟨(hT j.1 j.2).qty, (hT j.1 j.2).mark, (hT j.1 j.2).charge⟩, ?_⟩
  · rw [Fintype.card_prod, Fintype.card_coe, ← Nat.card_eq_fintype_card]
    rify at small ⊢
    apply le_of_sq_le_sq _ (by positivity)
    have hm : (W.card : ℝ) ^ 2 ≤ 2 ^ n := by
      refine (pow_le_pow_left₀ (by positivity) hw 2).trans ?_
      rw [← Real.rpow_mul_natCast (by positivity : (0 : ℝ) ≤ 2)]
      norm_num
    rw [mul_pow, sq ((2 : ℝ) ^ n)]
    gcongr
  · intro f cf hf
    exact d f (fun x => tiny (cf x)) fun w mw =>
      hy ⟨w, mw⟩ f (fun j => hf (⟨w, mw⟩, j))

open scoped Pointwise in
lemma stencil_of_buy {k : ℕ} {u : ℝ}
    (h : AsymptoticSpan (bundle r.edge r.width) (M.tray (k * r.mass) r.mark u)) (c : ℕ) :
    ∀ᶠ n in atTop, Stencil M (r.scale n) k n (c * n) (n * u) := by
  obtain ⟨A, hA, g, t⟩ := h c (1 / 2) (by norm_num)
  obtain ⟨P, hP, all⟩ := CaseOK.palette hA g
  filter_upwards [t, grow 1 ((Nat.card P * Nat.card M.S) * 2)] with n ht hs
  obtain ⟨hp, b⟩ := count_palette hP n
  rw [one_mul, pow_mul, pow_mul] at hs
  refine stencil_of_tests (P := P ^ n) (A := Words A n) hp ?_ ?_ ?_
  · rw [Request.mass_scale, mul_left_comm k n]
    exact all n
  · rw [Nat.card_fun]
    exact le_trans (by gcongr) hs
  · rw [Nat.cast_mul, show (n : ℝ) / 2 = 1 / 2 * n by ring]
    apply ht
    change (kit _ _).obj = _
    rw [kit_obj, ← bundle_smul]; rfl

lemma template (law : Laws) {k L H : ℕ} (ck : M.Cushion k)
    (hr : 0 < r.mass) (hL : 0 < L) :
    ∀ᶠ n in atTop, ∃ B : Block M (r.scale n),
      B.Good (bump M k) L H ∧ B.reserve ≤ n * (M.minimum r + bump M k) := by
  filter_upwards [stencil_of_buy (ck.buy law hr) (H * r.mass), eventually_ge_atTop 1,
    grow ((L * bump M k + H) * r.mass + 3) 1] with n hs hn big
  rw [show H * r.mass * n = H * (r.scale n).mass by rw [Request.mass_scale]; ring] at hs
  have nm : n ≤ (r.scale n).mass := by
    rw [Request.mass_scale]; exact Nat.le_mul_of_pos_right _ hr
  have := ck.nn r
  obtain ⟨B, g, e⟩ := hs.settle hn nm hL (by positivity) (by
    rw [Request.mass_scale]; rw [pow_one] at big
    nlinarith only [big, Nat.zero_le ((L * bump M k + H) * r.mass)])
  refine ⟨B, g, ?_⟩
  rw [e]
  unfold bump
  push_cast
  nlinarith [show (0 : ℝ) ≤ n * M.overhead by positivity]

end

section

open ErhDzBsd.NumberTheory.Transcendence Schanuel TensorPrice
open Filter

namespace Request

variable {S D : Type}

variable (r : Request S D) {n : ℕ}

instance small [Fintype D] [Finite S] (q : ℕ) : Finite {r : Request S D // r.mass ≤ q} :=
  Finite.of_injective
    (fun r => (r.val.edge,
      (fun i => (⟨r.val.width i, Nat.lt_succ_of_le ((r.val.width_le i).trans r.prop)⟩
        : Fin (q + 1))),
      (⟨r.val.mark, Nat.lt_succ_of_le (r.val.mark_le.trans r.prop)⟩ : Fin (q + 1))))
    (by
      rintro ⟨⟨_, _, _⟩, _⟩ ⟨⟨_, _, _⟩, _⟩
      simp [funext_iff])

lemma tiny [Fintype D] (h : r.mass = 0) : r.width = 0 :=
  funext fun i => Nat.eq_zero_of_le_zero (h ▸ r.width_le i)

def unit (e : D → Bool → S) [DecidableEq D] (i : D) : Request S D :=
  ⟨e, Pi.single i 1, 0⟩

lemma unit_mass [Fintype D] (e : D → Bool → S) [DecidableEq D] (i : D) :
    (unit e i).mass = 1 := by simp [unit, mass, Pi.single_apply]

def base (n : ℕ) : Request S D :=
  ⟨r.edge, fun i => r.width i / n, r.mark / n⟩

def rest (n : ℕ) : Request S D :=
  ⟨r.edge, fun i => Nat.mod (r.width i) n, 0⟩

lemma grid (n : ℕ) :
    n • (r.base n).width + (r.rest n).width = r.width :=
  funext fun _ => Nat.div_add_mod _ _

lemma base_width (n : ℕ) (i) : n * (r.base n).width i ≤ r.width i :=
  Nat.mul_div_le _ _

lemma base_mark (n : ℕ) : n * (r.base n).mark ≤ r.mark :=
  Nat.mul_div_le _ _

lemma base_mass [Fintype D] (n : ℕ) : n * (r.base n).mass ≤ r.mass := by
  rw [mass, mul_add, Finset.mul_sum]
  exact add_le_add (Finset.sum_le_sum fun i _ => r.base_width n i) (r.base_mark n)

lemma near_mark (hn : 0 < n) : r.mark ≤ n * (r.base n).mark + n :=
  (Nat.div_add_mod r.mark n).symm.le.trans (add_le_add le_rfl (Nat.mod_lt _ hn).le)

lemma rest_qty [Fintype D] (hn : 0 < n) : qty (r.rest n).width ≤ Fintype.card D * n := by
  simpa [rest, qty] using!
    (Finset.sum_le_sum (s := Finset.univ) (fun i _ => (Nat.mod_lt (r.width i) hn).le))

lemma scale_scale (a b) : (r.scale a).scale b = r.scale (b * a) := by
  simp [scale, mul_assoc, mul_smul]

end Request

lemma eventually_small {S D : Type} [Finite S] [Fintype D] {q : ℕ}
    {P : ℕ → Request S D → Prop} :
    (∀ᶠ n in atTop, ∀ r, r.mass ≤ q → P n r) ↔
      ∀ r, r.mass ≤ q → ∀ᶠ n in atTop, P n r := by
  simpa only [Subtype.forall] using (eventually_all (l := atTop)
    (p := fun (r : {r : Request S D // r.mass ≤ q}) n => P n r.val))

variable {M : Market} {D : Type} [Fintype D] {r : Request M.S D}

variable {k N L H s : ℕ}

lemma grid_all (law : Laws) (D : Type) [Fintype D] (ck : M.Cushion k)
    (hL : 0 < L) (q : ℕ) :
    ∃ n, 0 < n ∧ ∀ᶠ s in atTop, ∀ r : Request M.S D, r.mass ≤ q →
      Ships M (bump M k) L H s (r.scale n) (n * (M.minimum r + bump M k)) := by
  apply Eventually.exists (f := atTop)
  refine (eventually_gt_atTop 0).and ?_
  simp only [eventually_small]
  intro r _
  obtain h | h := Nat.eq_zero_or_pos r.mass
  · filter_upwards with n
    have := ck.nn r
    filter_upwards with s
    exact Ships.empty (by simp [Request.scale, r.tiny h]) (by positivity)
  filter_upwards [template (H := H) law ck h hL] with n g
  obtain ⟨B, d, e⟩ := g
  filter_upwards [B.fits] with s f
  exact Ships.one d f e

lemma per_bit (M : Market) (D : Type) [Fintype D] (hN : 2 * M.overhead ≤ N) :
    ∀ᶠ s in atTop, ∀ r : Request M.S D, Ships M N L H s r (qty r.width * (N : ℝ)) := by
  let b e := Request.unit (S := M.S) (D := D) e
  filter_upwards [eventually_all.mpr (fun e =>
    eventually_all.mpr (fun i => (serve M (b e i)).fits))] with s f
  intro r
  have one (i) : Ships M N L H s (b r.edge i) N := by
    have h : (b r.edge i).mass = 1 := Request.unit_mass ..
    exact Ships.one ((serve_good (by rw [h]; decide)).mono hN) (f _ _)
      (by simpa [serve, h] using (show (2 : ℝ) * M.overhead ≤ N by exact_mod_cast hN))
  refine Ships.sum (fun i => (one i).scale (r.width i)) (fun _ => rfl) ?_ ?_ ?_
  · ext; simp [Request.scale, b, Request.unit, Pi.single_apply]
  · simp [Request.scale, b, Request.unit]
  · simp [qty, Finset.sum_mul]

lemma grid_use {m d} (lim : M.Limit d) (hm : 0 < m)
    (base : Ships M N L H s ((r.base m).scale m) (m * (M.minimum (r.base m) + N)))
    (fallback : ∀ r : Request M.S D, Ships M N L H s r (qty r.width * (N : ℝ))) :
    Ships M N L H s r
      (M.minimum r + m * (d + N + Fintype.card D * (N : ℝ))) := by
  refine Ships.add base (fallback (r.rest m)) rfl rfl (r.grid m)
    (by simpa [Request.scale, Request.rest] using r.base_mark m) ?_
  rw [mul_add]
  have h := lim.copies (r := r) (b := r.base m) rfl (r.base_width m) (r.near_mark hm)
  have q := r.rest_qty hm
  rify at q
  linarith only [h, mul_le_mul_of_nonneg_right q (Nat.cast_nonneg N)]

lemma slots (C ε : ℝ) (hε : 0 < ε) :
    ∃ q : ℕ, ∀ n R : ℕ, 0 < n → ∃ t : ℕ,
      0 < t ∧ R ≤ t * n * q ∧ t * n * C ≤ ε * R + n * C := by
  obtain ⟨q, hq⟩ := exists_nat_gt (max (C / ε) 0)
  have q0 : 0 < q := by exact_mod_cast (le_max_right ..).trans_lt hq
  have e := (div_lt_iff₀ hε).mp ((le_max_left ..).trans_lt hq)
  refine ⟨q, fun n R hn => ?_⟩
  let t := R / (n * q)
  refine ⟨t + 1, Nat.succ_pos _, ?_, ?_⟩
  · rw [mul_assoc]
    exact ((Nat.div_lt_iff_lt_mul (by positivity)).mp (by exact Nat.lt_succ_self t)).le
  · push_cast
    have a : t * (n * q) ≤ R := Nat.div_mul_le_self ..
    rify at a
    linarith only [mul_le_mul_of_nonneg_left e.le (show (0 : ℝ) ≤ t * n by positivity),
      mul_le_mul_of_nonneg_left a hε.le]

theorem all_ships (law : Laws) (M : Market) :
    ∃ N, 0 < N ∧ ∀ (D : Type) [Fintype D] (L H : ℕ), 0 < L →
      ∃ s : ℕ, ∀ r : Request M.S D,
        Ships M N L H s r (M.minimum r + (M.ε : ℝ) * r.mass + s) := by
  obtain ⟨k, ck⟩ := M.cushion_exists law
  let N := bump M k
  refine ⟨N, by unfold N bump; omega, fun D _ L H hL => ?_⟩
  obtain ⟨d, lim, _⟩ := ck.limit
  let C := d + N + Fintype.card D * (N : ℝ)
  obtain ⟨q, hq⟩ := slots C M.ε (by exact_mod_cast M.pos)
  obtain ⟨n, hn, bases⟩ := grid_all (H := H) law D ck hL q
  have overhead : 2 * M.overhead ≤ N := by unfold N bump; omega
  apply Eventually.exists (f := atTop)
  filter_upwards [bases, per_bit (L := L) (H := H) M D overhead,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (n * C))] with s base fallback hs
  intro r
  obtain ⟨t, ht, le, e⟩ := hq n r.mass hn
  have hm : 0 < t * n := by positivity
  refine (grid_use lim hm ?_ fallback).mono ?_
  · have b := base (r.base (t * n)) (le_of_mul_le_mul_left
      ((r.base_mass (t * n)).trans le) hm)
    rw [← Request.scale_scale, Nat.cast_mul, mul_assoc]
    exact b.scale t
  · rw [add_assoc (M.minimum _), Nat.cast_mul]
    exact add_le_add le_rfl (e.trans (add_le_add le_rfl hs))

end

end Conjectures.Bsd.ShaFlatsIndstepV1.Stamp

/- A header names one leaf in each block. Invalid names have zero amplitude. -/

namespace Conjectures.Bsd.ShaFlatsIndstepV1.Stamp

section

section

variable {M : Market} {D : Type} {r : Request M.S D}

namespace Block

def encode (B : Block M r) : B.J ↪ Bits B.len :=
  (Function.Embedding.nonempty_of_card_le (by
    rw [bits_card]; exact Nat.le_pow_clog (by decide) _)).some

variable {B : Block M r} {N L H : ℕ}

lemma Good.nonempty [Fintype D] (g : B.Good N L H) : Nonempty B.J := by
  by_contra! h
  have := g.total (fun _ _ _ => false)
  simp [ask] at this

variable (B) (h : Nonempty B.J)

def dec (h : Nonempty B.J) (b : Bits B.len) : B.J := letI := h; Function.invFun B.encode b

lemma dec_enc (j) : B.dec h (B.encode j) = j :=
  letI := h; Function.leftInverse_invFun B.encode.injective j

def read (h : Nonempty B.J) (b : Bits B.len) : Leaf M r :=
  let l := B.leaf (B.dec h b)
  {l with toTerm := l.mul (if b ∈ Set.range B.encode then 1 else 0)}

lemma read_sum (x) (f : ℕ → ℕ → ℚ) :
    (∑ b, (B.read h b).ticket x * f (B.read h b).lo (B.read h b).hi) =
      ∑ j, (B.leaf j).ticket x * f (B.leaf j).lo (B.leaf j).hi := by
  symm
  refine Fintype.sum_of_injective B.encode B.encode.injective _ _ ?_ ?_
  · intro b hb; simp [Leaf.ticket, read, Term.core_mul, hb]
  · simp [Leaf.ticket, read, Term.core_mul, dec_enc]

end Block

end

structure Job where
  M : Market
  D : Type
  [finite : Fintype D]
  N : ℕ
  pos : 0 < N
  L : ℕ
  H : ℕ
  s : ℕ

instance (J : Job) : Fintype J.D := J.finite

structure Engine extends Job where
  r : Request M.S D
  w : ℕ
  b : ℕ
  wide : N * r.mass ≤ w
  big : s * r.mass ≤ b
  T : Train M r
  runs : T.Runs N L H s

namespace Engine

variable (E : Engine)

abbrev Code := Key E.M.A E.w E.b

abbrev Input := Pins E.r.width

abbrev BusMap := E.M.A → Bits E.w

def len (i : E.T.I) := (E.T.block i).len

abbrev Tag := ∀ i, Bits (E.len i)

def leaf (i) (t : Bits (E.len i)) :=
  (E.T.block i).read (E.runs.good i).nonempty t

def label (i) (t : Bits (E.len i)) :=
  (E.T.block i).dec (E.runs.good i).nonempty t

lemma mass : E.r.mass ≤ E.w :=
  (Nat.le_mul_of_pos_left _ E.pos).trans E.wide

lemma size : Nat.card E.T.I ≤ E.w := by
  rw [Nat.card_eq_fintype_card]; exact E.runs.length.trans E.mass

lemma short (i) : E.len i ≤ E.s := by
  unfold len Block.len
  exact Nat.clog_le_of_le_pow ((E.runs.fits i).card.trans (Nat.lt_two_pow_self).le)

def info (i) (t : Bits (E.len i)) : Key E.M.A E.s E.s where
  width a := ⟨(E.leaf i t).width a, Nat.lt_succ_of_le ((le_qty _ _).trans
    ((E.runs.fits i).width (E.label i t)))⟩
  exponent := ⟨(E.leaf i t).exponent, (E.runs.fits i).exponent (E.label i t)⟩
  lo := ⟨(E.leaf i t).lo, Nat.lt_succ_of_le ((E.runs.fits i).lo (E.label i t))⟩
  hi := ⟨(E.leaf i t).hi, Nat.lt_succ_of_le ((E.runs.fits i).hi (E.label i t))⟩

def headLen := ∑ i, E.len i

def head := E.M.publicLen E.headLen

def payload (t : E.Tag) (a : E.M.A) : ℕ :=
  ∑ i, ((E.info i (t i)).width a).val

lemma packed (t : E.Tag) : E.head + E.payload t =
    ∑ i, (E.T.block i).packed (E.label i (t i)) := by
  simp only [head, headLen, Market.public_sum, Block.packed, Finset.sum_add_distrib]
  rw [add_comm]
  ext; simp only [Pi.add_apply, payload, Finset.sum_apply]; rfl

lemma packed_qty (t) : qty (E.head + E.payload t) ≤ E.N * E.r.mass := by
  rw [E.packed, qty_sum]
  exact (Finset.sum_le_sum fun i _ => (E.runs.good i).width _).trans
    (by rw [← Finset.mul_sum]; exact Nat.mul_le_mul_left _ E.T.mass)

lemma packed_le (t a) : E.head a + E.payload t a ≤ E.w :=
  (le_qty (E.head + E.payload t) a).trans ((E.packed_qty t).trans E.wide)

lemma head_le (a) : E.head a ≤ E.w :=
  (Nat.le_add_right ..).trans (E.packed_le (fun _ _ => false) a)

lemma sum_le {f : E.T.I → ℕ} (h : ∀ i, f i ≤ E.s) : ∑ i, f i ≤ E.b :=
  (Finset.sum_le_sum fun i _ => h i).trans (by
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    rw [mul_comm]
    exact (Nat.mul_le_mul_left _ E.runs.length).trans E.big)

def code (t : E.Tag) : E.Code where
  width a := ⟨E.head a + E.payload t a, Nat.lt_succ_of_le (E.packed_le t a)⟩
  exponent := ⟨∑ i, (E.info i (t i)).exponent.val,
    (Int.natAbs_sum_le ..).trans (E.sum_le (fun _ => Signed.bound _))⟩
  lo := ⟨∑ i, (E.info i (t i)).lo.val, Nat.lt_succ_of_le
    (E.sum_le (fun _ => Fin.is_le _))⟩
  hi := ⟨∑ i, (E.info i (t i)).hi.val, Nat.lt_succ_of_le
    (E.sum_le (fun _ => Fin.is_le _))⟩

def valid (k : E.Code) : Prop :=
  (∀ a, E.head a ≤ (k.width a).val) ∧
  ∑ a, (k.width a).val ≤ E.N * E.r.mass ∧
  marked E.M k ≤ E.r.mark ∧
  charges E.M k ≤ max 0 E.T.reserve + E.N * (k.lo.val + (k.hi.val : ℝ))

lemma valid_code (t : E.Tag) : E.valid (E.code t) := by
  refine ⟨fun _ => Nat.le_add_right .., E.packed_qty t, ?_, ?_⟩
  · change E.M.markHom (E.head + E.payload t) ≤ _
    rw [E.packed, map_sum]
    exact (Finset.sum_le_sum fun i _ => (E.runs.good i).mark _).trans E.T.mark
  · change E.M.charge (E.head + E.payload t) ≤ _
    refine le_trans ?_ (add_le_add (le_max_right 0 E.T.reserve) le_rfl)
    rw [E.packed, map_sum]
    simp only [Train.reserve, code, Nat.cast_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => (E.runs.good i).charge _

end Engine

end

end Conjectures.Bsd.ShaFlatsIndstepV1.Stamp

/- Compact the occupied slots into an initial segment, then regroup the sum by keys. -/

namespace Conjectures.Bsd.ShaFlatsIndstepV1.Stamp

open RadixWire

namespace Ribbon

variable {n m p w : ℕ}

def padTo (w : ℕ) (x : Bits n) : Bits w :=
  fun i => if h : i.val < n then x ⟨_, h⟩ else false

def take (h : m ≤ n) (x : Bits n) : Bits m :=
  fun i => x ⟨_, i.isLt.trans_le h⟩

def drop (m : ℕ) (x : Bits n) : Bits n :=
  fun i => if h : m + i.val < n then x ⟨_, h⟩ else false

def tail (e : m + p = n) (x : Bits n) : Bits p :=
  fun i => x ⟨m + i.val, by omega⟩

def split (e : m + p = n) : Bits n ≃ Bits m × Bits p :=
  Equiv.ofBijective (fun x => (take (by omega) x, tail e x)) (by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    refine ⟨?_, by rw [Fintype.card_prod, bits_card, bits_card, bits_card, ← pow_add, e]⟩
    intro x y eq
    funext i
    obtain ⟨a, b⟩ := Prod.mk.inj eq
    by_cases h : i.val < m
    · exact congrFun a ⟨_, h⟩
    have g := congrFun b ⟨i.val - m, by omega⟩
    unfold tail at g
    simpa only [Nat.add_sub_of_le (by omega : m ≤ i.val)] using g)

lemma take_pad (e : m + p = n) (h : m ≤ w) (x : Bits n) :
    take h (padTo w x) = (split e x).1 := by
  funext i
  simp only [take, padTo, dite_eq_left (by omega : i.val < n)]
  rfl

lemma drop_pad (e : m + p = n) (h : n ≤ w) (x : Bits n) :
    drop m (padTo w x) = padTo w (split e x).2 := by
  change _ = padTo w (tail e x)
  funext i
  by_cases hp : i.val < p
  · simp [drop, padTo, tail, hp, show m + i.val < w by omega, show m + i.val < n by omega]
  · simp [drop, padTo, hp, show ¬m + i.val < n by omega]

variable {I : Type} [Fintype I] {s : ℕ}

def slices {d : I → ℕ} (e : ∑ i, d i = n)
    (j : (Σ i, Fin (d i)) ↪ Fin n) :
    Bits n ≃ ∀ i, Bits (d i) :=
  ((Equiv.ofBijective j ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨j.injective, by simpa [Fintype.card_sigma]⟩)).symm.arrowCongr
    (Equiv.refl Bool)).trans (Equiv.piCurry (fun i (_ : Fin (d i)) => Bool))

def slots {d : I → ℕ} (e : ∑ i, d i = n) :
    (Σ i, Fin (d i)) ↪ Fin n :=
  (Fintype.equivOfCardEq (by simpa [Fintype.card_sigma])).toEmbedding

def static {d : I → ℕ} (e : ∑ i, d i = n) :=
  slices e (slots e)

open Speed Speed.Radix

variable (d : I → Fin (s + 1))

def mask (p : I × Fin s) : Prop := p.2.val < (d p.1).val

lemma count_mask : pop (mask d) = ∑ i, (d i).val := by
  rw [pop_eq, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  have eq := pop_fin s (d i).val (d i).is_le
  rw [pop_eq] at eq
  exact eq

def place (p : Σ i, Fin (d i).val) : I × Fin s :=
  (p.1, ⟨p.2.val, p.2.isLt.trans_le (d p.1).is_le⟩)

omit [Fintype I] in
lemma place_inj : Function.Injective (place d) := by
  rintro ⟨i, k⟩ ⟨j, l⟩ h
  obtain ⟨rfl, e⟩ := Prod.mk.inj h
  have : k = l := Fin.ext (congrArg (@Fin.val s) e)
  rw [this]

def positions (e : ∑ i, (d i).val = n) : (Σ i, Fin (d i).val) ↪ Fin n where
  toFun p := ⟨(compact (mask d) (place d p)).val, by
    rw [← e, ← count_mask]
    exact (compact_lt _ _).mpr p.2.isLt⟩
  inj' := fun _ _ h => place_inj d ((compact (mask d)).injective (Fin.ext (congrArg (@Fin.val n) h)))

def dynamic (e : ∑ i, (d i).val = n) := slices e (positions d e)

def gather (x : Bits w) (i : I) (k : Fin s) : Bool :=
  unpack (mask d) (padTo _ x) (i,k)

lemma gather_pad (e : ∑ i, (d i).val = n) (h : n ≤ w) (x : Bits n) (i) :
    take (d i).is_le (gather d (padTo w x) i) = dynamic d e x i := by
  funext k
  let j := positions d e ⟨i, k⟩
  change (if h' : j.val < w then padTo w x ⟨j.val, h'⟩ else false) = x j
  rw [dite_eq_left (j.isLt.trans_le h)]
  simp only [padTo, dite_eq_left j.isLt]

end Ribbon

section

open Ribbon

namespace Engine

variable (E : Engine)

def pins (i) (x : E.Input) : Pins (E.T.req i).width :=
  fun j t => static (d := fun i => (E.T.req i).width j)
    (by simpa using congrFun E.T.width j) (x j t) i

lemma pins_rel {x x'} (i s) (h : E.r.layout.rel s x x') :
    (E.T.req i).layout.rel s (E.pins i x) (E.pins i x') := by
  rw [Request.rel] at *
  rw [E.T.edge]
  intro j t e
  unfold pins; rw [h j t e]

lemma pins_ask (x) : ∏ i, ask (E.pins i x) = ask x := by
  unfold ask
  by_cases h : ∀ j, x j false = x j true
  · simp [pins, h]
  rw [ite_eq_right h]
  obtain ⟨j, ne⟩ := not_forall.mp h
  have fail : ¬ ∀ i, E.pins i x j false = E.pins i x j true := by
    intro g; exact ne (Equiv.injective _ (funext g))
  obtain ⟨i, d⟩ := not_forall.mp fail
  exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right (fun g => d (g j)))

def cellSign (s i) (t : Bits (E.len i))
    (x : Pins (E.T.req i).width) (v : E.M.A → Bits E.s) :=
  (E.leaf i t).sign s x (fun a => take ((E.info i t).width a).is_le (v a))

def slots (t : E.Tag) (a : E.M.A) (i) := (E.info i (t i)).width a

def output (s : E.M.S) (t : E.Tag) (x : E.Input) (v : E.BusMap) : SignType :=
  let vv := fun a => gather (E.slots t a) (v a)
  ∏ i, E.cellSign s i (t i) (E.pins i x) (fun a => vv a i)

lemma output_local {s t x x'} {v v' : E.BusMap}
    (h : E.r.layout.rel s x x')
    (g : ∀ a, E.M.At s a → v a = v' a) :
    E.output s t x v = E.output s t x' v' := by
  refine Finset.prod_congr rfl fun i _ =>
    (E.leaf i (t i)).local_sign s (E.pins_rel i s h) ?_
  intro a e; simp only [g a e]

def checked (s) (k : E.Code) (t : E.Tag) (x : E.Input) (v : E.BusMap) :=
  keep (E.code t = k) (E.output s t x v)

def tags : Bits E.headLen ≃ E.Tag := static rfl

def emit (s) (k : E.Code) (x : E.Input) (y : Stock E.head) (v : E.BusMap) :=
  let t := E.tags (Market.hear s y)
  keep (Market.audible s y) (E.checked s k t x v)

lemma emit_local {s k x x'} {y y' : Stock E.head} {v v' : E.BusMap}
    (h : E.r.layout.rel s x x')
    (g : E.M.Sees s y y')
    (p : ∀ a, E.M.At s a → v a = v' a) :
    E.emit s k x y v = E.emit s k x' y' v' := by
  simp only [emit, checked, g.audible_eq, g.hear_eq, E.output_local h p]

lemma emit_sum (k x v) :
    (∑ y, ∏ s, (E.emit s k x y v : ℚ)) =
      ∑ t, if E.code t = k then ∏ s, (E.output s t x v : ℚ) else 0 := by
  refine (Market.sum_broadcast (fun s z => E.checked s k (E.tags z) x v)).trans ?_
  refine Fintype.sum_equiv E.tags _ _ (fun z => ?_)
  split <;> simp [checked, keep, *]

def form : Form E.M.S E.M.A E.r.width E.w E.b where
  valid := E.valid
  sign s k x y :=
    E.emit s k x (fun a => take (E.head_le a) (y a)) (fun a => drop (E.head a) (y a))

lemma digit_local (s) (k : E.Code) (x x' : E.Input) (y y' : Load k)
    (h : ∀ i t, E.r.edge i t = s → x i t = x' i t)
    (g : ∀ a t, E.M.edge a t = s → y a = y' a) :
    E.form.digit k x y s = E.form.digit k x' y' s := by
  have p a (e : E.M.At s a) : pad y a = pad y' a := by
    obtain ⟨t, e⟩ := e; unfold pad; rw [g a t e]
  refine E.emit_local ((E.r.rel ..).mpr h) ?_ ?_ <;> intro a e <;> simp only [p a e]

end Engine

end

section

open Ribbon

namespace Engine

variable (E : Engine)

variable {d : E.M.A → ℕ}

def expand (v : Stock d) : E.BusMap :=
  fun a => padTo E.w (v a)

def allocate (t : E.Tag) :
    Stock (E.payload t) ≃ (∀ i, Stock (E.leaf i (t i)).width) :=
  (Equiv.piCongrRight (fun a => dynamic (E.slots t a) (n := E.payload t a) rfl)).trans
    (Equiv.piComm _)

lemma output_exp (t s x) (v : Stock (E.payload t)) :
    E.output s t x (E.expand v) =
      ∏ i, (E.leaf i (t i)).sign s (E.pins i x) (E.allocate t v i) := by
  unfold output cellSign
  dsimp only
  refine Finset.prod_congr rfl fun i _ => congrArg _ (funext fun a => ?_)
  exact gather_pad (E.slots t a) rfl
    ((Nat.le_add_left ..).trans (E.packed_le t a)) (v a) i

def value (x : E.Input) (t : E.Tag) :=
  ∏ i, (E.leaf i (t i)).ticket (E.pins i x)

lemma output_sum (t x) :
    2 ^ (E.code t).exponent.val * (∑ v : Stock (E.payload t),
        ∏ s, (E.output s t x (E.expand v) : ℚ)) = E.value x t := by
  simp only [value, Leaf.ticket, Finset.prod_mul_distrib]
  congr 1
  · change 2 ^ (∑ i, (E.leaf i (t i)).exponent) = _
    induction Finset.univ (α := E.T.I) using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.prod_insert hi,
        zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0), ih]
  · unfold Term.core
    rw [Fintype.prod_sum]
    refine Fintype.sum_equiv (E.allocate t) _ _ (fun v => ?_)
    simp only [output_exp, cast_sign_prod]
    exact Finset.prod_comm

variable {k : E.Code}

def partitionLoads (e : ∀ a, E.head a + d a = (k.width a).val) :
    Load k ≃ Stock E.head × Stock d :=
  (Equiv.piCongrRight (fun a => split (e a))).trans
    (Equiv.arrowProdEquivProdArrow ..)

lemma digit_partition (e : ∀ a, E.head a + d a = (k.width a).val)
    (x s) (y : Load k) :
    E.form.digit k x y s = E.emit s k x (E.partitionLoads e y).1
      (E.expand (E.partitionLoads e y).2) := by
  simp only [Form.digit, form]
  exact congrArg₂ _
    (funext fun a => take_pad (e a) (E.head_le a) (y a))
    (funext fun a => drop_pad (e a) (k.width a).is_le (y a))

lemma invoice (hk : E.valid k) (x) : E.form.ticket k x =
    ∑ t, if E.code t = k then E.value x t else 0 := by
  let d a := (k.width a).val - E.head a
  have e a : E.head a + d a = (k.width a).val := Nat.add_sub_of_le (hk.1 a)
  unfold Form.ticket
  rw [Fintype.sum_equiv (E.partitionLoads e) _
      (fun v => ∏ s, (E.emit s k x v.1 (E.expand v.2) : ℚ))
      (by simp [E.digit_partition e]), Fintype.sum_prod_type, Finset.sum_comm]
  simp only [emit_sum]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  by_cases c : E.code t = k
  · simp only [ite_eq_left c]
    have dd : d = E.payload t := funext fun a =>
      Nat.add_left_cancel ((e a).trans (by rw [← c]; rfl))
    rw [dd, ← c, E.output_sum]
  · simp [c]

lemma transfer (x) (f : E.Code → ℚ) :
    (∑ k : E.form.Choice, E.form.ticket k.val x * f k.val) =
      ∑ t, E.value x t * f (E.code t) := by
  simp only [show ∀ k : E.form.Choice, E.form.ticket k.val x = _ from
    fun k => E.invoice (show E.valid k.val from k.prop) x,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Fintype.sum_eq_single (⟨E.code t, E.valid_code t⟩ : E.form.Choice)]
  · simp
  · intro k ne; simp [show E.code t ≠ k.val from fun e => ne (Subtype.ext e.symm)]

lemma total (x) : ∑ k : E.form.Choice, E.form.ticket k.val x = ask x := by
  have eq := E.transfer x (fun _ => 1)
  simp only [mul_one, value] at eq
  rw [eq, ← Fintype.prod_sum (fun i t => (E.leaf i t).ticket (E.pins i x)), ← E.pins_ask]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← (E.runs.good i).total]
  simpa only [leaf, mul_one] using! (E.T.block i).read_sum
    (E.runs.good i).nonempty (E.pins i x) (fun _ _ => 1)

lemma balance (x) : BalanceV3 E.L E.H (E.N * E.r.mass)
    (fun k : E.form.Choice => k.val.lo.val)
    (fun k => k.val.hi.val) (fun k => E.form.ticket k.val x) := by
  have sub (i) : BalanceV3 E.L E.H (E.N * (E.T.req i).mass)
      (fun t => (E.leaf i t).lo) (fun t => (E.leaf i t).hi)
      (fun t => (E.leaf i t).ticket (E.pins i x)) :=
    ((E.runs.good i).balance (E.pins i x)).transfer ((E.T.block i).read_sum _ _)
  refine ((BalanceV3.pi sub).mono (n := E.N * E.r.mass) (by
    rw [← Finset.mul_sum]; exact Nat.mul_le_mul_left _ E.T.mass)).transfer (fun t => ?_)
  exact E.transfer x (fun k => t k.lo.val k.hi.val)

end Engine

end

end Conjectures.Bsd.ShaFlatsIndstepV1.Stamp

/- Gate costs for finite tables, sign products, additions and comparisons. -/

namespace Conjectures.Bsd.ShaFlatsIndstepV1.Stamp

open RadixWire

def tableFee (u v : ℕ) := v * (2 ^ u * (2 * u + 1) + 4 * (1 + 2 ^ u))

lemma table {α β : Type} [Finite α] [Bus α] [Finite (Bus.Pin α)] [Bus β]
    [Finite (Bus.Pin β)] (f : α → β) {u : ℕ} (hu : width α ≤ u) :
    Gates f (tableFee u (width β)) := by
  have hc : Nat.card α ≤ 2 ^ u :=
    (Bus.card α).trans (Nat.pow_le_pow_right (by decide) hu)
  apply Cost.pins
  intro i
  let p (x a : α) : Prop := x = a ∧ Bus.send (f a) i = true
  have h : Cost (.own α) p (Nat.card α * (2 * width α + 1)) := by
    apply Cost.piConst
    intro a
    have h1 : Cost (.own α) (fun x => x = a) (2 * width α) :=
      ((Cost.own α).pair (Cost.const _ a) |>.map Gates.eq_pin).le (by omega)
    exact h1.andProp (Cost.const _ (Bus.send (f a) i = true))
  have g := (h.map Gates.existsFin).decide_wire _
  refine (g.congr ?_).le ?_
  · intro a
    simp [p]
  · gcongr

def signFee := tableFee (width (SignType × SignType)) (width SignType)

lemma signProduct {I : Type} (s : Finset I) :
    Gates (fun f : I → SignType => ∏ i ∈ s, f i) (s.card * signFee) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.card_empty, zero_mul, Finset.prod_empty]
    exact Cost.const _ _
  | @insert i s hi ih =>
    simp only [Finset.card_insert_of_notMem hi, Finset.prod_insert hi, add_mul, one_mul]
    have h := table (fun p : SignType × SignType => p.1 * p.2) le_rfl
    exact ((((Cost.own (I → SignType)).eval i).pair ih).map h).le (by rw [zero_add]; exact le_rfl)

def spanCost (m : ℕ) := (1 + m) * (1 + Nat.clog 2 m)

lemma span_left (m : ℕ) : 1 + m ≤ spanCost m :=
  Nat.le_mul_of_pos_right _ (by omega)

lemma span_right (m : ℕ) : 1 + Nat.clog 2 m ≤ spanCost m :=
  Nat.le_mul_of_pos_left _ (by omega)

lemma span_pos (m : ℕ) : 0 < spanCost m := (by omega : 0 < 1 + m).trans_le (span_left _)

lemma sum_limit {I : Type} [Fintype I] {m : ℕ} {x : I → ℕ} (h : ∀ i, x i ≤ m) :
    ∑ i, x i ≤ Nat.card I * m := by
  simpa only [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]
    using Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)

lemma product_bits (a m : ℕ) :
    a * m < 2 ^ (1 + Nat.clog 2 a + Nat.clog 2 m) := by
  rw [add_assoc, pow_add, pow_one, pow_add]
  have h := Nat.mul_le_mul (Nat.le_pow_clog (by decide : 1 < 2) a)
    (Nat.le_pow_clog (by decide : 1 < 2) m)
  have hp : 0 < 2 ^ Nat.clog 2 a * 2 ^ Nat.clog 2 m := by positivity
  omega

section

variable {σ : Type} {D : Deck σ} {I : Type} [Fintype I] {m k : ℕ}

lemma sumCost {x : σ → I → ℕ} (h : ∀ i, Cost D (fun z => x z i) k)
    {n : ℕ} (hb : ∀ z, ∑ i, x z i < 2 ^ n) :
    Cost D (fun z => ∑ i, x z i) (Nat.card I * (k + 16 * n)) := by
  simpa only [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card,
    mul_add] using Cost.sumBound Finset.univ n (f := x) (ks := fun _ => k) (fun i _ => h i) hb

def addFee (k : ℕ) := k + 64

lemma sumWith {x : σ → I → ℕ} {a : ℕ} (hi : Nat.card I ≤ m)
    (h : ∀ i, Cost D (fun z => x z i) k) (hb : ∀ z, a + ∑ i, x z i ≤ 2 * m) :
    Cost D (fun z => a + ∑ i, x z i) (addFee k * spanCost m) := by
  let n := 2 + Nat.clog 2 m
  have lim : 2 * m < 2 ^ n := by
    dsimp [n]
    rw [pow_add]
    have := Nat.le_pow_clog (by decide : 1 < 2) m
    have : 0 < 2 ^ Nat.clog 2 m := by positivity
    omega
  have h₁ (z : σ) : ∑ i, x z i < 2 ^ n :=
    (Nat.le_add_left ..).trans_lt ((hb z).trans_lt lim)
  have h₂ (z : σ) : a < 2 ^ n := (Nat.le_add_right ..).trans_lt ((hb z).trans_lt lim)
  refine (Cost.addN n (x := fun _ => a) h₂ h₁ (Cost.const D _) (sumCost h h₁)).le ?_
  simp only [zero_add]
  calc
    _ ≤ m * (k + 16 * n) + 16 * n := by gcongr
    _ ≤ addFee k * spanCost m := by
      unfold spanCost addFee
      dsimp [n]
      ring_nf
      omega

end

end Conjectures.Bsd.ShaFlatsIndstepV1.Stamp

namespace Conjectures.Bsd.ShaFlatsIndstepV1.Stamp

open RadixWire

def cmpFee (i j : ℕ) := (16 * (i + j) + 24) * (1 + Nat.clog 2 (i + j)) + 1

section

variable {σ I J : Type} [Fintype I] [Fintype J] {D : Deck σ} {m : ℕ}

lemma compareCost {x : σ → I → ℕ} {y : σ → J → ℕ} (a : ℕ)
    (hx : ∀ i, Cost D (fun z => x z i) 0) (hy : ∀ i, Cost D (fun z => y z i) 0)
    (bx : ∀ z i, x z i ≤ m) (by' : ∀ z i, y z i ≤ m) :
    Cost D (fun z => ∑ i, x z i ≤ a + ∑ i, y z i)
      (cmpFee (Nat.card I) (Nat.card J) * (1 + Nat.clog 2 m)) := by
  let c := min a (Nat.card I * m)
  let n := 1 + Nat.clog 2 (Nat.card I + Nat.card J) + Nat.clog 2 m
  have lim : Nat.card I * m + Nat.card J * m < 2 ^ n := by
    rw [← add_mul]
    exact product_bits _ _
  have hc : c ≤ Nat.card I * m := min_le_right ..
  have l (z) : ∑ i, x z i < 2 ^ n :=
    (sum_limit (bx z)).trans_lt ((Nat.le_add_right ..).trans_lt lim)
  have r (z) : c + ∑ i, y z i < 2 ^ n :=
    (Nat.add_le_add hc (sum_limit (by' z))).trans_lt lim
  have rhs := Cost.addN n (x := fun _ => c)
    (fun z => (Nat.le_add_right ..).trans_lt (r z))
    (fun z => (Nat.le_add_left ..).trans_lt (r z))
    (Cost.const D c) (sumCost hy (fun z => (Nat.le_add_left ..).trans_lt (r z)))
  have g := (Cost.ltN n r l rhs (sumCost hx l)).notProp
  refine (g.congr ?_).le ?_
  · intro z
    have := sum_limit (bx z)
    dsimp [c]
    apply propext
    omega
  · unfold cmpFee
    dsimp [n]
    ring_nf
    omega

lemma againstCost {x : σ → I → ℕ} (a : ℕ)
    (hx : ∀ i, Cost D (fun z => x z i) 0) (bx : ∀ z i, x z i ≤ m) :
    Cost D (fun z => ∑ i, x z i ≤ a) (cmpFee (Nat.card I) 0 * (1 + Nat.clog 2 m)) := by
  simpa using compareCost (y := fun _ (_ : Empty) => 0) a hx
    (fun _ => Cost.const _ _) bx (fun _ _ => Nat.zero_le _)

end

end Conjectures.Bsd.ShaFlatsIndstepV1.Stamp

/- Each unit of integer cost gives one copy of the corresponding width. -/

namespace Conjectures.Bsd.ShaFlatsIndstepV1.Stamp

open RadixWire

namespace Market

variable (M : Market)

def denom : ℕ := ∏ a, (M.cost a).den

lemma denom_pos : 0 < M.denom := Finset.prod_pos fun _ _ => Rat.den_pos _

def coin (a : M.A) : ℤ :=
  ↑(M.denom / (M.cost a).den) * (M.cost a).num

lemma coin_eq (a) : (M.coin a : ℝ) = M.denom * (M.cost a : ℝ) := by
  have dvd : (M.cost a).den ∣ M.denom :=
    Finset.dvd_prod_of_mem _ (Finset.mem_univ a)
  unfold coin
  rw [Int.cast_mul, Int.cast_natCast, show ((M.cost a).num : ℝ) = (M.cost a : ℝ) * (M.cost a).den by
    exact_mod_cast (Rat.mul_den_eq_num _).symm, mul_comm (M.cost a : ℝ),
    ← mul_assoc, ← Nat.cast_mul, Nat.div_mul_cancel dvd]

end Market

abbrev Market.Stripe (M : Market) := Σ a, Fin (M.coin a).toNat

lemma Market.stripe_value (M : Market) (a : M.A) :
    ((M.coin a).toNat : ℝ) = M.denom * (M.cost a : ℝ) := by
  rw [← coin_eq]
  have h : 0 ≤ (M.coin a : ℝ) := by
    rw [coin_eq]
    exact mul_nonneg (Nat.cast_nonneg _) (M.costs_nn _)
  have h' : 0 ≤ M.coin a := by exact_mod_cast h
  exact_mod_cast Int.toNat_of_nonneg h'

abbrev Job.Coupon (J : Job) := Fin (J.M.denom * J.N) × Bool

def Job.checkFee (J : Job) :=
  Nat.card J.M.A * 10 + 2 * cmpFee (Nat.card J.M.A) 0 +
    cmpFee (Nat.card J.M.Stripe) (Nat.card J.Coupon) + 3

namespace Engine

variable (E : Engine)

abbrev loadSize := E.w + E.b

def levy (k : E.Code) (a : E.M.Stripe) := (k.width a.1).val

def credit (k : E.Code) (p : E.toJob.Coupon) :=
  if p.2 then k.hi.val else k.lo.val

def creditBase := ⌊(E.M.denom : ℝ) * max 0 E.T.reserve⌋₊

lemma funded (k : E.Code) :
    (∑ a, E.levy k a ≤ E.creditBase + ∑ p, E.credit k p) ↔
    charges E.M k ≤ max 0 E.T.reserve + E.N * (k.lo.val + (k.hi.val : ℝ)) := by
  have hp : 0 < (E.M.denom : ℝ) := by exact_mod_cast E.M.denom_pos
  have hn : 0 ≤ (E.M.denom : ℝ) * max 0 E.T.reserve :=
    mul_nonneg hp.le (le_max_left ..)
  have hl : (∑ a, E.levy k a : ℕ) = ∑ a, (E.M.coin a).toNat * (k.width a).val := by
    simp [levy, Market.Stripe, Fintype.sum_sigma]
  have hr : (∑ p, E.credit k p : ℕ) = E.M.denom * E.N * (k.lo.val + k.hi.val) := by
    simp [credit, Job.Coupon, Fintype.sum_prod_type, add_comm]
  unfold creditBase charges
  rw [hl, hr, ← Nat.floor_add_natCast hn, Nat.le_floor_iff (by positivity)]
  rw [← mul_le_mul_iff_right₀ hp (b := ∑ a, ((k.width a).val : ℝ) * (E.M.cost a : ℝ))]
  push_cast
  rw [Finset.mul_sum, mul_add (E.M.denom : ℝ)]
  simp only [Market.stripe_value, mul_assoc, mul_left_comm, mul_comm]

lemma bit_window {x m : ℕ} (h : x ≤ 2 * m) :
    Nat.clog 2 (x + 1) ≤ 2 + Nat.clog 2 m := by
  apply Nat.clog_le_of_le_pow
  rw [pow_add]
  have := Nat.le_pow_clog (by decide : 1 < 2) m
  have : 0 < 2 ^ Nat.clog 2 m := by positivity
  omega

lemma single_window {x m : ℕ} (h : x ≤ m) :
    Nat.clog 2 (x + 1) ≤ 1 + Nat.clog 2 m := by
  apply Nat.clog_le_of_le_pow
  rw [pow_add]
  have := Nat.le_pow_clog (by decide : 1 < 2) m
  have : 0 < 2 ^ Nat.clog 2 m := by positivity
  omega

lemma valid_wire : Gates E.valid (E.toJob.checkFee * spanCost E.loadSize) := by
  let D := Deck.own E.Code
  have key : Cost D (keyEquiv E.M.A E.w E.b) 0 := Cost.own E.Code
  have hw (a) : Cost D (fun k => (k.width a).val) 0 :=
    (key.fst.eval a).map (Gates.fin_val _)
  have bw (k : E.Code) a : (k.width a).val ≤ E.loadSize :=
    (k.width a).is_le.trans (Nat.le_add_right ..)
  have costH : Cost D (fun k => ∀ a, E.head a ≤ (k.width a).val)
      (Nat.card E.M.A * (8 * Nat.clog 2 (E.w + 1) + 1) + Nat.card E.M.A) := by
    have h : Cost D (fun k a => E.head a ≤ (k.width a).val)
        (Nat.card E.M.A * (8 * Nat.clog 2 (E.w + 1) + 1)) := by
      apply Cost.piConst
      intro a
      let c : Fin (E.w + 1) := ⟨E.head a, Nat.lt_succ_of_le (E.head_le a)⟩
      exact ((Cost.const D c).pair (key.fst.eval a) |>.map (Gates.fin_le _)).le (by omega)
    exact h.map Gates.allFin
  have costW := againstCost (x := fun (k : E.Code) a => (k.width a).val) (E.N * E.r.mass) hw bw
  have costM : Cost D (fun k => marked E.M k ≤ E.r.mark)
      (cmpFee (Nat.card E.M.A) 0 * (1 + Nat.clog 2 E.loadSize)) := by
    apply againstCost
    · intro a
      by_cases h : E.M.cost a = 0
      · simpa [h] using hw a
      · simp only [ite_eq_right h]
        exact Cost.const _ _
    · intro k a
      split
      · exact bw k a
      · exact Nat.zero_le _
  have costP : Cost D (fun k => charges E.M k ≤
      max 0 E.T.reserve + E.N * (k.lo.val + (k.hi.val : ℝ)))
      (cmpFee (Nat.card E.M.Stripe) (Nat.card E.toJob.Coupon) * (1 + Nat.clog 2 E.loadSize)) := by
    refine (compareCost (x := E.levy) (y := E.credit) E.creditBase
      (fun i => hw i.1) ?_ (fun k i => bw k i.1) ?_).congr (fun k => propext (E.funded k))
    · rintro ⟨j, b⟩
      cases b
      · exact key.snd.snd.fst.map (Gates.fin_val _)
      · exact key.snd.snd.snd.map (Gates.fin_val _)
    · rintro k ⟨j, b⟩
      apply le_trans _ (Nat.le_add_left E.b E.w)
      cases b
      · exact k.lo.is_le
      · exact k.hi.is_le
  refine (costH.andProp (costW.andProp (costM.andProp costP))).le ?_
  have h := single_window (m := E.loadSize) (Nat.le_add_right E.w E.b)
  have h₀ := Nat.mul_le_mul_left (Nat.card E.M.A) h
  refine le_trans ?_ (Nat.mul_le_mul_left _ (span_right E.loadSize))
  unfold Job.checkFee
  ring_nf at h₀ ⊢
  omega

end Engine

end Conjectures.Bsd.ShaFlatsIndstepV1.Stamp

/- Summing shifted exponents uses a constant correction for the local biases. -/

namespace Conjectures.Bsd.ShaFlatsIndstepV1.Stamp

open RadixWire

def Job.lookupFee (J : Job) := tableFee J.s (width (Key J.M.A J.s J.s))
def Job.codeFee (J : Job) := (Nat.card J.M.A + 3) * addFee J.lookupFee

namespace Engine

variable (E : Engine)

lemma info_wire (i : E.T.I) :
    Cost (.own E.Tag) (fun t => keyEquiv E.M.A E.s E.s (E.info i (t i))) E.toJob.lookupFee := by
  have h := table (E.info i) ((width_bits _).le.trans (E.short i))
  exact (((Cost.own E.Tag).eval i).map h).le (by rw [zero_add]; exact le_rfl)

lemma bias (t : E.Tag) :
    E.b - Fintype.card E.T.I * E.s +
        ∑ i, (Signed.equiv E.s (E.info i (t i)).exponent).val =
      (Signed.equiv E.b (E.code t).exponent).val := by
  have h : Fintype.card E.T.I * E.s ≤ E.b := by
    rw [mul_comm]
    exact (Nat.mul_le_mul_left _ E.runs.length).trans E.big
  have each (i) : ((Signed.equiv E.s (E.info i (t i)).exponent).val : ℤ) =
      (E.info i (t i)).exponent.val + E.s := by
    have := (E.info i (t i)).exponent.bound
    simp only [Signed.equiv, Equiv.coe_fn_mk]
    omega
  have summed : ((∑ i, (Signed.equiv E.s (E.info i (t i)).exponent).val : ℕ) : ℤ) =
      (E.code t).exponent.val + ↑(Fintype.card E.T.I * E.s) := by
    rw [Nat.cast_sum]
    simp only [each, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, Nat.cast_mul, code]
  change _ = ((E.code t).exponent.val + E.b).toNat
  omega

lemma collect {n a : ℕ} (g : E.Tag → Fin (n + 1)) (x : E.Tag → E.T.I → ℕ)
    (hn : n ≤ 2 * E.loadSize)
    (h : ∀ i, Cost (.own E.Tag) (fun t => x t i) E.toJob.lookupFee)
    (e : ∀ t, a + ∑ i, x t i = (g t).val) :
    Cost (.own E.Tag) g (addFee E.toJob.lookupFee * spanCost E.loadSize) := by
  have hi : Nat.card E.T.I ≤ E.loadSize := E.size.trans (Nat.le_add_right ..)
  have r := sumWith (a := a) (x := x) hi h (fun t => (e t).le.trans ((g t).is_le.trans hn))
  have u : Cost (.own E.Tag) (fun t => (g t).val)
      (addFee E.toJob.lookupFee * spanCost E.loadSize) := r.congr e
  exact Cost.fin (fun t => (g t).isLt) u

lemma code_wire :
    Gates E.code (E.toJob.codeFee * spanCost E.loadSize) := by
  let D := Deck.own E.Tag
  let C := addFee E.toJob.lookupFee * spanCost E.loadSize
  have hw : Cost D (fun t => (E.code t).width) (Nat.card E.M.A * C) := by
    apply Cost.piConst
    intro a
    exact E.collect (a := E.head a) _ (fun t i => ((E.info i (t i)).width a).val)
      (by unfold loadSize; omega)
      (fun i => ((E.info_wire i).fst.eval a).map (Gates.fin_val _)) (fun _ => rfl)
  have he : Cost D (fun t => Signed.equiv E.b (E.code t).exponent) C :=
    E.collect (a := E.b - Fintype.card E.T.I * E.s) _
      (fun t i => (Signed.equiv E.s (E.info i (t i)).exponent).val)
      (by unfold loadSize; omega) (fun i => by
        have h : Cost D (fun t => Signed.equiv E.s (E.info i (t i)).exponent)
            E.toJob.lookupFee := (E.info_wire i).snd.fst
        exact h.map (Gates.fin_val _)) E.bias
  have he' : Cost D (fun t => (E.code t).exponent) C := he
  have hl : Cost D (fun t => (E.code t).lo) C :=
    E.collect (a := 0) _ (fun t i => (E.info i (t i)).lo.val)
      (by unfold loadSize; omega) (fun i => (E.info_wire i).snd.snd.fst.map (Gates.fin_val _))
      (fun _ => zero_add _)
  have hh : Cost D (fun t => (E.code t).hi) C :=
    E.collect (a := 0) _ (fun t i => (E.info i (t i)).hi.val)
      (by unfold loadSize; omega) (fun i => (E.info_wire i).snd.snd.snd.map (Gates.fin_val _))
      (fun _ => zero_add _)
  exact (hw.pair (he'.pair (hl.pair hh))).le (by unfold C Job.codeFee; ring_nf; exact le_rfl)

lemma key_width : width E.Code ≤ (Nat.card E.M.A + 4) * (1 + Nat.clog 2 E.loadSize) := by
  change width ((E.M.A → Fin (E.w + 1)) × Signed E.b × Fin (E.b + 1) × Fin (E.b + 1)) ≤ _
  rw [width_prod, width_prod, width_prod, width_fun, width_fin, width_fin,
    show width (Signed E.b) = width (Fin (2 * E.b + 1)) from rfl, width_fin]
  have w := single_window (m := E.loadSize) (Nat.le_add_right E.w E.b)
  have b := single_window (m := E.loadSize) (show E.b ≤ E.w + E.b by omega)
  have e := bit_window (m := E.loadSize) (x := 2 * E.b) (by unfold loadSize; omega)
  have h := Nat.mul_le_mul_left (Nat.card E.M.A) w
  rw [add_mul, mul_add 4]
  omega

end Engine

end Conjectures.Bsd.ShaFlatsIndstepV1.Stamp

/- Only the occupied slots matter. The verified permutation routes them all at once. -/

namespace Conjectures.Bsd.ShaFlatsIndstepV1.Stamp

open RadixWire

namespace Ribbon

open Speed Speed.Radix

variable {I : Type} [Fintype I] {w m n s : ℕ}

def routeFee (s : ℕ) :=
  s * (8 * Nat.clog 2 (s + 1)) + 2 ^ shield 1000100 * (1 + s) * (2 + Nat.clog 2 s)

omit [Fintype I] in
lemma compFee (s : ℕ) (hi : Nat.card I ≤ m) :
    compactCost (I × Fin s) Bool ≤
      2 ^ shield 1000100 * (1 + s) * (2 + Nat.clog 2 s) * spanCost m := by
  unfold compactCost spanCost
  rw [Nat.card_prod, Nat.card_fin, width_bool]
  have u : 1 + Nat.card I * s ≤ (1 + s) * (1 + m) := by
    nlinarith [Nat.mul_le_mul_right s hi]
  have v : Nat.clog 2 (Nat.card I * s) ≤ Nat.clog 2 m + Nat.clog 2 s := by
    apply Nat.clog_le_of_le_pow
    rw [pow_add]
    exact Nat.mul_le_mul (hi.trans (Nat.le_pow_clog (by decide) _))
      (Nat.le_pow_clog (by decide) _)
  have q : 1 + 1 + Nat.clog 2 (Nat.card I * s) ≤
      (2 + Nat.clog 2 s) * (1 + Nat.clog 2 m) := by nlinarith
  refine (Nat.mul_le_mul (Nat.mul_le_mul_left _ u) q).trans ?_
  exact le_of_eq (by ac_rfl)

lemma pad_free (n w : ℕ) : Gates (@padTo n w) 0 := by
  apply Cost.piZero
  intro i
  by_cases h : i.val < n
  · simp only [padTo, dite_eq_left h]
    exact (Cost.own _).eval _
  · simp only [padTo, dite_eq_right h]
    exact Cost.const _ _

lemma gather_wire (hi : Nat.card I ≤ m) :
    Gates (fun p : (I → Fin (s + 1)) × Bits w => gather p.1 p.2)
      (routeFee s * spanCost m) := by
  let α := (I → Fin (s + 1)) × Bits w
  let D := Deck.own α
  have h := Cost.own α
  have hm : Cost D (fun p => mask p.1)
      (Nat.card (I × Fin s) * (8 * Nat.clog 2 (s + 1))) := by
    apply Cost.piConst
    intro i
    exact (((Cost.const D i.2.castSucc).pair (h.fst.eval i.1)).map
      (Gates.fin_lt (s + 1))).le (by omega)
  have u := (hm.pair (h.snd.map (pad_free w (Nat.card (I × Fin s))))).map unpack_gates
  refine Cost.le (u.bind (l := 0) ?_) ?_
  · exact Cost.piZero fun i => Cost.piZero fun k => (Cost.last _ _).eval (i,k)
  · simp only [add_zero, routeFee, add_mul]
    apply Nat.add_le_add _ (compFee s hi)
    rw [Nat.card_prod, Nat.card_fin, mul_assoc, mul_comm _ (spanCost _)]
    exact Nat.mul_le_mul_right _ (hi.trans ((by omega : m ≤ 1 + m).trans (span_left _)))

end Ribbon

end Conjectures.Bsd.ShaFlatsIndstepV1.Stamp

/- Build the routing table once for the entire product of cell signs. -/

namespace Conjectures.Bsd.ShaFlatsIndstepV1.Stamp

open Ribbon

def Job.cellFee (J : Job) :=
  tableFee (J.s + (2 * J.s + Nat.card J.M.A * J.s)) (width SignType)

def Job.outputFee (J : Job) :=
  Nat.card J.M.A * (J.lookupFee + routeFee J.s) + (J.cellFee + signFee)

namespace Engine

variable (E : Engine)

lemma cell_wire (s i) :
    Gates (fun p : Bits (E.len i) × Pins (E.T.req i).width × (E.M.A → Bits E.s) =>
      E.cellSign s i p.1 p.2.1 p.2.2) E.toJob.cellFee := by
  apply table
  rw [width_prod, width_prod, width_bits, width_fun E.M.A, width_bits]
  have h : width (Pins (E.T.req i).width) = 2 * qty (E.T.req i).width := by
    unfold Pins qty
    rw [width_pi, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [width_fun, width_bits, Nat.card_eq_fintype_card, Fintype.card_bool]
  rw [h]
  exact Nat.add_le_add (E.short i) (Nat.add_le_add
    (Nat.mul_le_mul_left _ ((E.T.req i).qty_le.trans (E.runs.fits i).mass)) le_rfl)

lemma pins_wire (i) : Gates (E.pins i) 0 := by
  refine Cost.piZero fun j => Cost.piZero fun t => Cost.piZero fun k => ?_
  exact (((Cost.own E.Input).eval j).eval t).eval
    (Ribbon.slots (d := fun i => (E.T.req i).width j)
      (n := E.r.width j) (by simpa using congrFun E.T.width j) ⟨i,k⟩)

lemma slot_wire (a) :
    Gates (fun t => E.slots t a) (Nat.card E.T.I * E.toJob.lookupFee) :=
  Cost.piConst fun i => (E.info_wire i).fst.eval a

lemma output_wire (s : E.M.S) :
    Gates (fun p : E.Tag × E.Input × E.BusMap => E.output s p.1 p.2.1 p.2.2)
      (E.toJob.outputFee * spanCost E.loadSize) := by
  let α := E.Tag × E.Input × E.BusMap
  let D := Deck.own α
  let v (p : α) a := gather (E.slots p.1 a) (p.2.2 a)
  have hi : Nat.card E.T.I ≤ E.loadSize := E.size.trans (Nat.le_add_right ..)
  have h := Cost.own α
  have hv : Cost D v (Nat.card E.M.A * (Nat.card E.T.I * E.toJob.lookupFee +
      routeFee E.s * spanCost E.loadSize)) := by
    apply Cost.piConst
    intro a
    exact (((h.fst.map (E.slot_wire a)).pair (h.snd.snd.eval a)).map
      (gather_wire hi)).le (by simp)
  have hc : Cost (D.add v) (fun p i =>
      E.cellSign s i (p.1 i) (E.pins i p.2.1) (fun a => v p a i))
      (Nat.card E.T.I * E.toJob.cellFee) := by
    apply Cost.piConst
    intro i
    have g : Cost (D.add v) (fun p a => v p a i) 0 :=
      Cost.piZero fun a => ((Cost.last D v).eval a).eval i
    have inp := h.weaken v
    exact (((inp.fst.eval i).pair ((inp.snd.fst.map (E.pins_wire i)).pair g)).map
      (E.cell_wire s i)).le (by simp)
  refine (hv.bind (hc.map (signProduct Finset.univ))).le ?_
  rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
  have hle : Nat.card E.T.I ≤ spanCost E.loadSize :=
    hi.trans ((by omega : E.loadSize ≤ 1 + E.loadSize).trans (span_left _))
  calc
    _ ≤ Nat.card E.M.A * (spanCost E.loadSize * E.toJob.lookupFee +
        routeFee E.s * spanCost E.loadSize) +
        (spanCost E.loadSize * E.toJob.cellFee + spanCost E.loadSize * signFee) := by gcongr
    _ = _ := by unfold Job.outputFee; ring

end Engine

end Conjectures.Bsd.ShaFlatsIndstepV1.Stamp

/- Check the header on incident edges and compare the computed key with the supplied key. -/

namespace Conjectures.Bsd.ShaFlatsIndstepV1.Stamp

open Ribbon

def Job.signFee (J : Job) :=
  3 * Nat.card J.M.A + J.codeFee + 2 * (Nat.card J.M.A + 4) +
    J.outputFee + 8 * width SignType

namespace Engine

variable (E : Engine)

lemma hear_wire (s : E.M.S) :
    Gates (fun y : Stock E.head => Market.hear s y) 0 := by
  apply Cost.piZero
  intro i
  exact ((Cost.own (Stock E.head)).eval (E.M.via s)).eval
    ⟨i.val, by simp [head, Market.publicLen, Market.via_live]⟩

lemma tags_wire : Gates E.tags 0 := by
  refine Cost.piZero fun i => Cost.piZero fun k => ?_
  exact (Cost.own (Bits E.headLen)).eval (Ribbon.slots (d := E.len) rfl ⟨i, k⟩)

lemma audible_wire (s : E.M.S) :
    Gates (fun y : Stock E.head => Market.audible s y)
      (Nat.card E.M.A * (2 * E.w) + Nat.card E.M.A) := by
  let D := Deck.own (Stock E.head)
  have h : Cost D (fun y a => E.M.At s a → E.M.tell (Market.hear s y) a = y a)
      (Nat.card E.M.A * (2 * E.w)) := by
    apply Cost.piConst
    intro a
    by_cases ha : E.M.At s a
    · simp only [ha, true_implies]
      have ht : Cost D (fun y => E.M.tell (Market.hear s y) a) 0 := by
        apply Cost.piZero
        intro i
        exact (E.hear_wire s).eval
          ⟨i.val, i.isLt.trans_le (by simp [Market.publicLen]; split <;> omega)⟩
      exact ((ht.pair ((Cost.own _).eval a)).map Gates.eq_pin).le
        (by simp only [zero_add, width_bits]; exact Nat.mul_le_mul_left _ (E.head_le a))
    · simp only [ha, false_implies]
      exact (Cost.const D True).le (Nat.zero_le _)
  exact h.map Gates.allFin

lemma sign_wire (s : E.M.S) :
    Gates (fun p : E.Code × E.Input × E.BusMap => E.form.sign s p.1 p.2.1 p.2.2)
      (E.toJob.signFee * spanCost E.loadSize) := by
  let α := E.Code × E.Input × E.BusMap
  let D := Deck.own α
  let y (p : α) : Stock E.head := fun a => take (E.head_le a) (p.2.2 a)
  let v (p : α) : E.BusMap := fun a => drop (E.head a) (p.2.2 a)
  have input := Cost.own α
  have hy : Cost D y 0 := by
    refine Cost.piZero fun a => Cost.piZero fun i => ?_
    exact (input.snd.snd.eval a).eval ⟨i.val, i.isLt.trans_le (E.head_le a)⟩
  have hv : Cost D v 0 := by
    refine Cost.piZero fun a => Cost.piZero fun i => ?_
    by_cases h : E.head a + i.val < E.w
    · simp only [v, drop, dite_eq_left h]
      exact (input.snd.snd.eval a).eval ⟨_, h⟩
    · simp only [v, drop, dite_eq_right h]
      exact Cost.const _ _
  have ht := (hy.map (E.hear_wire s)).map E.tags_wire
  have hc := ((ht.map E.code_wire).pair input.fst).map Gates.eq_pin
  have ho := (ht.pair (input.snd.fst.pair hv)).map (E.output_wire s)
  have hz := Cost.const D (0 : SignType)
  refine ((hy.map (E.audible_wire s)).itePin (hc.itePin ho hz) hz).le ?_
  have h₁ : 1 ≤ spanCost E.loadSize := span_pos _
  have h₂ : E.w ≤ spanCost E.loadSize :=
    (by unfold loadSize; omega : E.w ≤ 1 + E.loadSize).trans (span_left _)
  have h₃ := E.key_width.trans (Nat.mul_le_mul_left _ (span_right _))
  have h₄ := Nat.mul_le_mul_left (Nat.card E.M.A) h₂
  have h₅ := Nat.mul_le_mul_left (Nat.card E.M.A) h₁
  have h₆ := Nat.mul_le_mul_left (width SignType) h₁
  unfold Job.signFee
  ring_nf at h₃ h₄ h₅ h₆ ⊢
  omega

end Engine

end Conjectures.Bsd.ShaFlatsIndstepV1.Stamp

/- Choose the hardware constant before seeing the request or the available bus sizes. -/

namespace Conjectures.Bsd.ShaFlatsIndstepV1.Stamp

def Job.fuel (J : Job) := J.s + J.checkFee + J.signFee + 1

lemma allowance {c B w b : ℕ} (h : c ≤ B) :
    c * spanCost (w + b) ≤ hardware w b B := by
  unfold spanCost hardware
  rw [← mul_assoc, ← add_assoc 1 w, shield_eq]
  exact Nat.mul_le_mul (Nat.mul_le_mul_right _ h)
    (le_self_pow₀ (by omega) (by decide))

theorem Engine.sound (E : Engine) {B : ℕ} (hb : E.toJob.fuel ≤ B)
    (hr : E.T.reserve ≤ E.M.minimum E.r + (E.M.ε : ℝ) * E.r.mass + B) :
    Sound E.M E.r E.N E.L E.H B E.form := by
  have hc : E.toJob.checkFee ≤ B := (by unfold Job.fuel at hb; omega)
  have hs : E.toJob.signFee ≤ B := (by unfold Job.fuel at hb; omega)
  refine ⟨E.total, E.balance, fun s k _ => E.digit_local s k,
    fun _ hk => hk.2.1, fun _ hk => hk.2.2.1, ?_,
    E.valid_wire.le (allowance hc), fun s => (E.sign_wire s).le (allowance hs)⟩
  intro k hk z hz
  refine hk.2.2.2.trans ?_
  rw [add_right_comm (z + _)]
  refine add_le_add (max_le ?_ (hr.trans (add_le_add (add_le_add
    (E.M.minimum_le hz) le_rfl) le_rfl))) le_rfl
  have hε : 0 < (E.M.ε : ℝ) := by exact_mod_cast E.M.pos
  have := hz.1
  positivity

end Conjectures.Bsd.ShaFlatsIndstepV1.Stamp

open Conjectures.Bsd.ShaFlatsIndstepV1.Stamp

theorem Conjectures.Bsd.FlatsIndstepStampApiV1 : (Conjectures.Bsd.ShaFlatsIndstepV1.StampAPIProp) := by
  intro law
  refine ⟨fun M => ?_⟩
  obtain ⟨N, pos, h⟩ := all_ships law M
  refine ⟨N, pos, ?_⟩
  intro D _ L H hL _
  obtain ⟨s, g⟩ := h D L H hL
  let J : Job := ⟨M, D, N, pos, L, H, s⟩
  have bs : s ≤ J.fuel := by unfold Job.fuel; change s ≤ s + _ + _ + 1; omega
  refine ⟨J.fuel, Nat.succ_pos _, ?_⟩
  intro r w b wide big
  obtain ⟨T, runs, e⟩ := g r
  let E : Engine := ⟨J, r, w, b, wide, (Nat.mul_le_mul_right _ bs).trans big, T, runs⟩
  exact ⟨E.form, E.sound le_rfl (e.trans (add_le_add le_rfl (Nat.cast_le.mpr bs)))⟩

end
