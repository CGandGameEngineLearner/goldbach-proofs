import Conjectures.TriangleLogSaving.Ny04.ForwardData
namespace XFour.Catalog
open Finset

def target (c : Row) : Finset ℕ := {c.i,c.j,c.k}
def ok (n : ℕ) (c : Row) (d : Coeff) : Prop :=
  Tri c.i c.j c.k ∧
  (c.x ≠ 0 → c.x ∈ D ∧ through c.x = target c) ∧
  (n < 38 → oneColor c.color (target c)) ∧
  (38 ≤ n → relation d.p d.q c.i c.j c.k d.u d.v d.s d.t d.w) ∧
  (38 ≤ n → d.p < d.q)
instance (n : ℕ) (c : Row) (d : Coeff) : Decidable (ok n c d) := by
  unfold ok
  infer_instance

def endpoint (n : ℕ) (c : Row) (d : Coeff) (p : ℕ) : Prop :=
  p ∉ target c ∧
  (n < 38 → oneColor c.color {p}) ∧
  (38 ≤ n → p = d.p ∨ p = d.q)
instance (n : ℕ) (c : Row) (d : Coeff) (p : ℕ) : Decidable (endpoint n c d p) := by
  unfold endpoint
  infer_instance

set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
lemma rowsOK : ∀ n ∈ range 70, ok n (row n) (coeff n) := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
lemma edgesOK : ∀ n ∈ range 70, ∀ p ∈ I, can n p → endpoint n (row n) (coeff n) p := by
  decide +kernel

end XFour.Catalog
