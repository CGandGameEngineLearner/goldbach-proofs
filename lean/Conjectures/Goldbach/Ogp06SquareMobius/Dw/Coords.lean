import Conjectures.Goldbach.Ogp06SquareMobius.Dw.Seeds

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from the Goldbach-Proofs contributors, Conjectures.Goldbach.Ogp06SquareLiouville.Dw.Coords.
-- Upstream CGandGameEngineLearner/goldbach-proofs at 5b5d540fdaa4244bf90d73743b45a325aa4e216f.
-- See LICENSE in the repository root and https://www.apache.org/licenses/LICENSE-2.0.
-- Changes: local module paths and a separate namespace for the Mobius proof.
namespace OgpMobiusProof

/-! Addresses of the affine chart. -/
noncomputable section
namespace OGP.Dw.Family
open R40.PAdic R44 R47 Finset
variable {f : Family} (m : f.G → ℕ)

def encode (b : f.V → Bool) (w : f.Addr) (v : f.V) : ℤ :=
  if isOdd v then 2*(w v:ℤ)+1 else (w v:ℤ)+(if b v then 1 else 0)
def decode (b : f.V → Bool) (u : f.V → ℤ) (v : f.V) : ℕ :=
  if isOdd v then (u v / 2).toNat else (u v - if b v then 1 else 0).toNat

theorem decode_encode (b : f.V → Bool) (w : f.Addr) : decode b (encode b w) = w := by
  funext v
  unfold decode encode
  split_ifs <;> omega

theorem code_ok (b : f.V → Bool) (w : f.Addr) : core (spec m) b (encode b w) := by
  constructor
  · intro v
    right
    unfold encode
    split_ifs <;> omega
  change band (encode b w)
  intro v e
  exact ⟨w v,by rw [encode,e,ite_eq_left rfl]⟩

def stamp (b : f.V → Bool) (w : f.Addr) : Tile (spec m) := ⟨b,encode b w,code_ok m b w⟩

def addr (v : Tile (spec m)) : f.Addr := decode (f:=f) v.face v.pos

@[simp] theorem addr_stamp (b : f.V → Bool) (w : f.Addr) :
    addr m (stamp m b w) = w := decode_encode _ _

theorem encode_addr (x : Tile (spec m)) : encode x.face (addr m x) = x.pos := by
  funext v
  have b : (if x.face v then (1:ℤ) else 0) ≤ x.pos v :=
    (x.valid.1 v).resolve_left (by simp)
  have h : band (f:=f) x.pos := x.valid.2
  unfold encode addr decode
  by_cases e : isOdd v = true
  · obtain ⟨n,hn⟩ := h v e
    simp only [e,ite_true]
    split_ifs at b <;> omega
  simp only [ite_eq_right e]
  split_ifs at b ⊢ <;> omega

@[simp] theorem stamp_addr (x : Tile (spec m)) : stamp m x.face (addr m x) = x :=
  R45.Key.ext rfl (encode_addr m x)

theorem stamp_cost (b : f.V → Bool) (w : f.Addr) :
    mass w ≤ cost (stamp m b w) ∧ cost (stamp m b w) ≤ 2*mass w + Fintype.card f.V := by
  change mass w ≤ ∑ i, (encode b w i).natAbs ∧
    (∑ i, (encode b w i).natAbs) ≤ 2*mass w+Fintype.card f.V
  constructor
  · unfold mass
    apply sum_le_sum
    intro i _
    unfold encode
    split_ifs <;> omega
  have h : 2*mass w + Fintype.card f.V = ∑ i, (2*w i + 1) := by
    rw [sum_add_distrib,← Finset.mul_sum,sum_const,card_univ,smul_eq_mul,mul_one]
    rfl
  rw [h]
  apply sum_le_sum
  intro i _
  unfold encode
  split_ifs <;> omega

theorem addr_cost (v : Tile (spec m)) : mass (addr m v) ≤ cost v := by
  have t := (stamp_cost m v.face (addr m v)).1
  rwa [stamp_addr] at t

variable {p : ℕ} [hp : Fact p.Prime] (D : Scale p)
def weightAt (D : Scale p) (a : Bool) (n : ℕ) := if a then D.gauss n else D.odd n
def weight (b : f.V → Bool) (w : f.Addr) :=
  ∏ g, weightAt D (b (ga g)) (w (ga g))

theorem weight_ne (b : f.V → Bool) (w : f.Addr) : weight D b w ≠ 0 := by
  apply prod_ne_zero_iff.mpr
  intro g _
  unfold weightAt
  split
  · exact D.gauss_ne _
  exact D.odd_ne _

def slope (f : Family) := 8*Fintype.card f.G
def extra (f : Family) (p : ℕ) := (192*p+8)*Fintype.card f.G

theorem weight_bound (h : 48 ≤ p) (b : f.V → Bool) (w : f.Addr) :
    ‖weight D b w‖ ≤ base D^(extra f p+slope f*mass w) ∧
    ‖(weight D b w)⁻¹‖ ≤ base D^(extra f p+slope f*mass w) := by
  have one (g : f.G) :
      ‖weightAt D (b (ga g)) (w (ga g))‖ ≤ base D^(8*mass w+(192*p+8)) ∧
      ‖(weightAt D (b (ga g)) (w (ga g)))⁻¹‖ ≤ base D^(8*mass w+(192*p+8)) := by
    have a : w (ga g) ≤ mass w := single_le_sum (f:=w) (fun _ _ => Nat.zero_le _) (mem_univ _)
    unfold weightAt
    split
    · have u := D.gauss_norm h (w (ga g))
      rw [← base_power D,← pow_mul] at u
      exact u.imp (fun x => x.trans (pow_le_pow_right₀ (base_large D).le (by omega)))
        (fun x => x.trans (pow_le_pow_right₀ (base_large D).le (by omega)))
    have u := D.odd_norm h (w (ga g))
    rw [← base_power D,← pow_mul] at u
    exact u.imp (fun x => x.trans (pow_le_pow_right₀ (base_large D).le (by omega)))
      (fun x => x.trans (pow_le_pow_right₀ (base_large D).le (by omega)))
  have e : base D^(extra f p+slope f*mass w) =
      ∏ _ : f.G, base D^(8*mass w+(192*p+8)) := by
    rw [prod_const,card_univ,← pow_mul]
    unfold extra slope
    congr 1
    ring
  rw [e,weight,norm_prod,← Finset.prod_inv_distrib,norm_prod]
  exact ⟨prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun g _ => (one g).1),
    prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun g _ => (one g).2)⟩

def table (x : Tile (spec m) → ℂ_[p]) (b : f.V → Bool) : f.Store p :=
  fun w => (weight D b w)⁻¹ * x (stamp m b w)

def realize (X : (f.V → Bool) → f.Store p) (v : Tile (spec m)) :=
  weight D v.face (addr m v) * X v.face (addr m v)

theorem table_realize (X : (f.V → Bool) → f.Store p) (b : f.V → Bool) :
    table m D (realize m D X) b = X b := by
  funext w
  rw [table,realize,addr_stamp]
  exact inv_mul_cancel_left₀ (weight_ne D b w) _

theorem table_ext {x y : Tile (spec m) → ℂ_[p]}
    (e : ∀ b, table m D x b = table m D y b) : x = y := by
  funext v
  have h := congrFun (e v.face) (addr m v)
  simp only [table,stamp_addr] at h
  exact mul_left_cancel₀ (inv_ne_zero (weight_ne D v.face (addr m v))) h

theorem read_at (x : Tile (spec m) → ℂ_[p]) (b : f.V → Bool) (w : f.Addr) :
    read x b (encode b w) = weight D b w * table m D x b w := by
  rw [read_valid x (code_ok m b w),table,mul_inv_cancel_left₀ (weight_ne D b w)]
  rfl
end OGP.Dw.Family
