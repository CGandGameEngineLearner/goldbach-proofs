import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace CollatzOffset

open Finset

def T (x : ℕ) := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

def V (k x : ℕ) : ℕ := Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k

def J (h x : ℕ) : ℕ := ((range h).filter (fun i => V i x % 2 = 1)).card

def P (h x : ℕ) := (V h x, J h x)

theorem J_succ (h x : ℕ) : J (h+1) x = J h x + V h x % 2 := by
  unfold J
  rw [range_add_one, filter_insert]
  split
  · rename_i he
    rw [card_insert_of_notMem (by simp), he]
  · rename_i ho
    rw [show V h x % 2 = 0 by omega, Nat.add_zero]

private theorem step (x w : ℕ) : T (x + 2*w) = T x + w * 3^(x % 2) := by
  have hm : (x + 2*w) % 2 = x % 2 := by omega
  unfold T
  rw [hm]
  by_cases he : x % 2 = 0
  · rw [ite_eq_left he, ite_eq_left he, he, pow_zero, mul_one]
    omega
  · rw [ite_eq_right he, ite_eq_right he, show x % 2 = 1 by omega, pow_one]
    omega

/-- Shifting by a whole block keeps the odd count and shifts the endpoint affinely. -/
theorem block (h x u : ℕ) :
    V h (x + u * 2^h) = V h x + u * 3^(J h x) ∧ J h (x + u * 2^h) = J h x := by
  induction h generalizing u with
  | zero =>
    have hz (z : ℕ) : J 0 z = 0 := rfl
    simp [V, hz]
  | succ h ih =>
    have ⟨hv,hj⟩ := ih (2*u)
    rw [show 2*u*2^h = u*2^(h+1) by ring] at hv hj
    rw [mul_assoc 2] at hv
    constructor
    · change T (V h _) = T (V h x) + _
      rw [hv, step, J_succ, pow_add, mul_assoc]
    · rw [J_succ, J_succ h x, hv, hj]
      omega

theorem shift {h H : ℕ} (hh : h ≤ H) (x u : ℕ) :
    V h (x + u * 2^H) = V h x + u * (2^(H-h) * 3^(J h x)) ∧
      J h (x + u * 2^H) = J h x := by
  have e := block h x (u * 2^(H-h))
  rwa [mul_assoc, ← pow_add, Nat.sub_add_cancel hh, mul_assoc] at e

theorem pair_shift_iff (h x y u : ℕ) :
    P h (x + u*2^h) = P h (y + u*2^h) ↔ P h x = P h y := by
  simp only [P, Prod.mk.injEq, (block h x u).1, (block h x u).2,
    (block h y u).1, (block h y u).2]
  constructor
  · rintro ⟨hv,hj⟩
    rw [hj] at hv
    exact ⟨Nat.add_right_cancel hv, hj⟩
  · rintro ⟨hv,hj⟩
    exact ⟨by rw [hv,hj], hj⟩

private theorem powers {i j m n : ℕ} (e : 2^i * 3^m = 2^j * 3^n) :
    i = j ∧ m = n := by
  have le {a b c d : ℕ} (v : 2^a * 3^c = 2^b * 3^d) : b ≤ a := by
    by_contra! h
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h
    rw [hk, pow_add, pow_succ, mul_assoc, mul_assoc] at v
    have w := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0 < 2)) v
    have odd3 (r : ℕ) : 3^r % 2 = 1 := by
      induction r with
      | zero => decide
      | succ r ih => rw [pow_succ]; omega
    have q := odd3 c
    rw [w] at q
    omega
  have eq := le_antisymm (le e.symm) (le e)
  subst j
  have h := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0 < 2)) e
  exact ⟨rfl, (pow_right_inj₀ (by decide : 0 < (3 : ℕ)) (by decide)).mp h⟩

abbrev Record := Σ _ : ℕ, ℕ × ℕ

def slope (H : ℕ) (p : Record) := 2^(H-p.1) * 3^p.2.2

def line (H : ℕ) (p : Record) (u : ℕ) := p.2.1 + u * slope H p

private theorem unique_crossing {H u v : ℕ} {p q : Record}
    (hp : p.1 ≤ H) (hq : q.1 ≤ H) (hne : p ≠ q)
    (hu : line H p u = line H q u) (hv : line H p v = line H q v) : u = v := by
  by_contra huv
  unfold line at hu hv
  have hh : slope H p = slope H q := by
    have e : ((u : ℤ) - v) * ((slope H p : ℤ) - slope H q) = 0 := by
      have hu' := congrArg (fun z : ℕ => (z : ℤ)) hu
      have hv' := congrArg (fun z : ℕ => (z : ℤ)) hv
      push_cast at hu' hv'
      linarith
    rcases mul_eq_zero.mp e with w | w
    · exact False.elim (huv (by omega))
    · omega
  have e := powers hh
  rw [hh] at hu
  have hi := Nat.add_right_cancel hu
  apply hne
  rcases p with ⟨i,x,m⟩
  rcases q with ⟨j,y,n⟩
  dsimp at e hi hp hq
  obtain ⟨rfl,rfl,rfl⟩ : i = j ∧ x = y ∧ m = n := by omega
  rfl

theorem separate (H : ℕ) (A : Finset Record) (hA : ∀ p ∈ A, p.1 ≤ H) :
    ∃ B : Finset ℕ, B.card ≤ A.card ^ 2 ∧ ∀ u ∉ B, Set.InjOn (fun p => line H p u) A := by
  classical
  let hit (r : Record × Record) (u : ℕ) : Prop := line H r.1 u = line H r.2 u
  let bad (r : Record × Record) := if h : ∃ u, hit r u then h.choose else 0
  refine ⟨(A ×ˢ A).image bad, card_image_le.trans (by rw [card_product, sq]), ?_⟩
  intro u hu p hp q hq he
  by_contra hne
  have hex : ∃ v, hit (p,q) v := ⟨u,he⟩
  have hb : hit (p,q) (bad (p,q)) := by
    unfold bad
    rw [dite_eq_left hex]
    exact hex.choose_spec
  apply hu
  exact mem_image.mpr ⟨(p,q), mem_product.mpr ⟨hp,hq⟩,
    unique_crossing (hA p hp) (hA q hq) hne hb he⟩

theorem count (S : Finset ℕ) (H : ℕ) :
    ∃ B : Finset ℕ, B.card ≤ S.card ^ 2 * (H + 1) ^ 2 ∧ ∀ u : ℕ, u ∉ B →
      ((S ×ˢ range (H + 1)).image (fun a => V a.2 (a.1 + u * 2 ^ H))).card =
        ∑ h ∈ range (H + 1), (S.image (P h)).card := by
  classical
  let A : Finset Record := (range (H+1)).sigma (fun h => S.image (P h))
  have ha (p : Record) (hp : p ∈ A) : p.1 ≤ H :=
    mem_range_succ_iff.mp (mem_sigma.mp hp).1
  obtain ⟨B,hB,hs⟩ := separate H A ha
  have c : A.card = ∑ h ∈ range (H + 1), (S.image (P h)).card := card_sigma _ _
  have b : A.card ≤ S.card * (H+1) := by
    rw [c]
    calc
      _ ≤ ∑ _h ∈ range (H+1), S.card := sum_le_sum (fun _ _ => card_image_le)
      _ = _ := by simp [mul_comm]
  refine ⟨B, hB.trans ?_, ?_⟩
  · rw [← mul_pow]
    exact Nat.pow_le_pow_left b _
  intro u hu
  have e : (S ×ˢ range (H+1)).image (fun a => V a.2 (a.1 + u * 2^H)) =
      A.image (fun p => line H p u) := by
    ext z
    constructor
    · intro hz
      obtain ⟨⟨x,h⟩,hm,rfl⟩ := mem_image.mp hz
      obtain ⟨hx, hh⟩ := mem_product.mp hm
      exact mem_image.mpr ⟨⟨h,P h x⟩, mem_sigma.mpr ⟨hh,mem_image_of_mem _ hx⟩,
        (shift (mem_range_succ_iff.mp hh) x u).1.symm⟩
    · intro hz
      obtain ⟨⟨h,p⟩, hm,rfl⟩ := mem_image.mp hz
      obtain ⟨hh,hp⟩ := mem_sigma.mp hm
      change p ∈ S.image (P h) at hp
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
      exact mem_image.mpr ⟨(x,h), mem_product.mpr ⟨hx,hh⟩,
        (shift (mem_range_succ_iff.mp hh) x u).1⟩
  rw [e, card_image_of_injOn (hs u hu), c]

end CollatzOffset

theorem Conjectures.Collatz.ImageOffsetSeparation : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let V : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let J : ℕ → ℕ → ℕ := fun h x => ((Finset.range h).filter (fun i => V i x % 2 = 1)).card; let P : ℕ → ℕ → ℕ × ℕ := fun h x => (V h x, J h x); ∀ S : Finset ℕ, ∀ H : ℕ, ∃ B : Finset ℕ, B.card ≤ S.card ^ 2 * (H + 1) ^ 2 ∧ ∀ u : ℕ, u ∉ B → (((S ×ˢ Finset.range (H + 1)).image (fun a => V a.2 (a.1 + u * 2 ^ H))).card = ∑ h ∈ Finset.range (H + 1), (S.image (P h)).card))) := by
  exact CollatzOffset.count
