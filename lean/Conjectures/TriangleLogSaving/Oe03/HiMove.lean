import Conjectures.TriangleLogSaving.Oe03.HiCommon

namespace O3.Hi
open Finset hiding fold
open OE OE.Hi
variable {U Y : ℕ → ℕ} {S M : Finset ℕ}


def target (i : ℕ) : ℕ := (0xa09f08ee9a6c3690c828ee0278c55fc4ee3d2f101eebfd9526d2a3aa37c33df8ecacca14f137c3992322eba62b2c01a140de699ab1057ebf08810e29a1ccdb7e8b7cb56c3390a85a5bb5b41c58abec076d24ca9feb010e020caee49aaa5f40fd7a3625eb9576bb11184c4fdf270225c2719b164b91fd88f99682347721ef1b9a967d78c9071d6aebd6a2de3fad5671b403f91368816d343217e09826640c5a628ccd5e61f4eafe2d5d586006194a128968fa114364bf9bd3096159b1f884bb12ff2d5d7950c333a7f25472df99b393229c3b2c5643693c3227f1ed53ec6fb780431810387b7b56b762774ed83f94123a12ce1a9e139cd08d4df349c2c61f4a6d0b6666236fd4d66247f43863ac99287ca3474ba2fc8e922b87dde47802155d095ebbae0eff0ec8aab84d82bfdce87603dc59cbb471ca59c7a57e13540879824268000000000000000000000000000000000000000000 >>> (i * 171)) % 2^171

lemma target_eq : ∀ i ∈ L, target i = T i := by decide +kernel

def err (a : Atom) := a.z ^^^ target a.t

def inside (M : Finset ℕ) (z : ℕ) := D.filter (fun j => z.testBit j) ⊆ M

structure Moves (U : ℕ → ℕ) (M : Finset ℕ) : Prop where
  small : M.card ≤ 81
  bound : ∀ i < 16, inside M (U i ^^^ T i)

lemma under (m : Moves U M) {i : ℕ} (hi : i < 16) :
    inside M (err (obj U Y i)) := by
  simp only [err,obj,target_eq _ (mem_range.mpr hi)]
  exact m.bound _ hi

lemma together {a b : ℕ} (ha : inside M a) (hb : inside M b) : inside M (a ||| b) := by
  intro j hj
  obtain ⟨hj,hh⟩ := mem_filter.mp hj
  rw [Nat.testBit_or, Bool.or_eq_true] at hh
  exact hh.elim (fun h => ha (mem_filter.mpr ⟨hj,h⟩)) (fun h => hb (mem_filter.mpr ⟨hj,h⟩))

lemma low (m : Moves U M) {a : ℕ} (ha : inside M a) : pop a ≤ 81 := by
  rw [pop_eq,wt]
  exact (card_le_card ha).trans m.small

def near (a : Atom) : Bool := decide (pop (err a) ≤ 81)
def close (a b : Atom) : Bool := decide (pop (err a ||| err b) ≤ 81)

lemma near_obj (m : Moves U M) {i : ℕ} (hi : i < 16) : near (obj U Y i) = true :=
  decide_eq_true (low m (under m hi))

lemma close_obj (m : Moves U M) {i j : ℕ} (hi : i < 16) (hj : j < 16) :
    close (obj U Y i) (obj U Y j) = true :=
  decide_eq_true (low m (together (under m hi) (under m hj)))

lemma row_cover (h : Model U Y S) {i : ℕ} (hi : i < 16) : inside S (Y i) := by
  intro j hj
  obtain ⟨hj,hb⟩ := mem_filter.mp hj
  exact h.sub i hi (mem_filter.mpr ⟨mem_range.mpr
    ((mem_range.mp hj).trans (by decide : 171 < 175)),hb⟩)

def joined (b c : Atom) : Bool :=
  decide (pop (b.y ||| c.y) ≤ 6) && close b c && agrees b c

lemma joined_obj (h : Model U Y S) (m : Moves U M) {i j : ℕ} (hi : i < 16) (hj : j < 16) :
    joined (obj U Y i) (obj U Y j) = true := by
  rw [joined,Bool.and_eq_true,Bool.and_eq_true]
  refine ⟨⟨decide_eq_true ?_,close_obj m hi hj⟩,agrees_obj h hi hj⟩
  rw [pop_eq,wt]
  exact (card_le_card (together (row_cover h hi) (row_cover h hj))).trans h.small

end O3.Hi
