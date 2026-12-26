import Conjectures.Bsd.FlatsIndstepSpeedFromBoxV1.Waste
import Conjectures.Bsd.FlatsIndstepSpeedFromBoxV1.Ranks

/-
Block assembly, Deal.
Adapted from openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2
under Apache-2.0, OAI/NumberTheory/HeckeWeil/Flats/Speed/Assemble/Deal.lean.
-/

noncomputable section

open Conjectures.Bsd.PatchUpperFaithfulV3.V3
open Conjectures.Bsd.ShaFlatsIndstepV1
open Conjectures.Bsd.ShaFlatsIndstepV1.Scale
open scoped Classical

/-!
# Dealing grids sorted by required room
-/

namespace Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Assemble

open scoped Classical

/-- Column loads differ by at most an item weight bound. -/
lemma column_compare {m n M : ℕ} (v : Fin (m * n) → ℕ)
    (mono : Monotone v) (max : ∀ i, v i ≤ M) (a b : Fin n) :
    ∑ i : Fin m, v (finProdFinEquiv (i, a)) ≤
      (∑ i : Fin m, v (finProdFinEquiv (i, b))) + M := by
  cases m with
  | zero => simp
  | succ m =>
    rw [Fin.sum_univ_castSucc,
      Fin.sum_univ_succ (fun i : Fin (m + 1) => v (finProdFinEquiv (i, b)))]
    refine Nat.add_le_add ((Finset.sum_le_sum ?_).trans (Nat.le_add_left _ _)) (max _)
    intro i _
    apply mono
    simp [Fin.le_iff_val_le_val, mul_add]
    omega

lemma column_bound {m n M : ℕ} (v : Fin (m * n) → ℕ)
    (mono : Monotone v) (max : ∀ i, v i ≤ M) (a : Fin n) :
    n * (∑ i : Fin m, v (finProdFinEquiv (i, a))) ≤
      (∑ j, v j) + n * M := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun b _ => column_compare v mono max a b
  rw [← finProdFinEquiv.sum_comp v, Fintype.sum_prod_type, Finset.sum_comm]
  simpa [Finset.sum_add_distrib] using h

abbrev Row (c : Scale) := Fin (fanout c)

namespace Stage

variable {c : Scale} (s : Stage c)

/-- Grid in a given deal position, sorting by room -/
def rank (a : s.Report) : s.Grid → s.Grid :=
  Tuple.sort (fun i => (aggregate (a i)).room)

/-- Dealing cyclically to columns (new blocks) -/
def deal (a : s.Report) (b : s.dst.Block) (i : Row c) : s.Grid :=
  s.rank a (finProdFinEquiv (i, b))

def dealEquiv (a : s.Report) : s.dst.Block × Row c ≃ s.Grid :=
  (Equiv.prodComm ..).trans <|
    finProdFinEquiv.trans (Tuple.sort (fun i => (aggregate (a i)).room))

lemma rank_gates : Gates s.rank (c.T ^ 32) := by
  let P := Nat.card s.Pos * s.cellP
  let M := Nat.card s.Pos * s.cellM
  have h : Cost (.own s.Report) (fun a i => (aggregate (a i)).room)
      (Nat.card s.Grid * c.T ^ 2) := by
    apply Cost.piConst
    intro i
    have fields : Cost (.own s.Report) (fun a => scoreEquiv M P (aggregate (a i))) (c.T ^ 2) :=
      (((Cost.own s.Report).eval i).map
        (aggregation_cost s.Pos s.pos_le s.pos_log (s.cell_exp_log.trans (by omega))
          (s.cell_room_log.trans (by omega)))).le (by omega)
    exact fields.snd.fst
  have a : Nat.clog 2 (P + 1) ≤ 8 * c.h := by
    have u := logSucc P
    have v : Nat.clog 2 P ≤ 5 * c.h := s.grid_room_log
    have := c.h_pos
    omega
  have b : s.grids ≤ c.T := by simpa only [Grid, Nat.card_fin] using s.grid_le
  have d : Nat.clog 2 s.grids ≤ c.h := by simpa only [Grid, Nat.card_fin] using s.grid_log
  refine (h.map (order_gates c b d a)).le ?_
  exact Tsum c ((Nat.mul_le_mul_right _ s.grid_le).trans_eq
    (show c.T * c.T ^ 2 = c.T ^ 3 by ring)) le_rfl (by decide) (by decide)

lemma overhead :
    s.dst.count * (Nat.card s.Pos * s.cellP) * s.dst.hop ≤ radixExtra * s.src.U := by
  have f : slots c ≤ fanout c := by
    rw [slots_pow, fanout_pow]
    exact expLe (by omega)
  have count : s.dst.count * Nat.card s.Pos * slots c ≤ s.src.count := by
    rw [← s.grid_card, Grid, Nat.card_fin, grids, mul_comm _ (slots c), ← mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ f)
  calc
    _ = s.dst.count * Nat.card s.Pos * slots c * (Nat.card s.Slot * s.dst.hop) := by
      unfold cellP
      ring
    _ ≤ s.src.count * (radixExtra * s.src.volume) := by
      rw [s.short_volume]
      exact Nat.mul_le_mul_right _ count
    _ = _ := by rw [mul_left_comm, s.src.vol_full]

/-- Under lightness, each column room load fits the next slot count. -/
lemma load (a : s.Report) (light : s.Light (s.total a)) (b : s.dst.Block) :
    ∑ i, (aggregate (a (s.deal a b i))).room.val ≤ s.dst.calls := by
  let value := fun i => (aggregate (a i)).room
  have mono : Monotone (fun i => (value (s.rank a i)).val) :=
    fun _ _ e => Tuple.monotone_sort value e
  let M := Nat.card s.Pos * s.cellP
  have bound :
      s.dst.count * (∑ i, (aggregate (a (s.deal a b i))).room.val) ≤
        (s.total a).room.val + s.dst.count * M := by
    have eq : (s.total a).room.val = ∑ i, (value (s.rank a i)).val :=
      (Equiv.sum_comp (Tuple.sort value) (fun i => (value i).val)).symm
    rw [eq]
    exact column_bound (m := fanout c) _ mono
      (fun i => Nat.le_of_lt_succ (value _).isLt) b
  unfold Light at light
  apply Nat.le_of_mul_le_mul_left _ s.dst.count_pos
  apply Nat.le_of_mul_le_mul_right _ s.dst.hop_pos
  refine (Nat.mul_le_mul_right _ bound).trans ?_
  rw [add_mul, mul_assoc s.dst.count s.dst.calls, s.dst.calls_full, s.dst.vol_full]
  refine (Nat.add_le_add light s.overhead).trans ?_
  rw [roomLine, radixExtra, Level.U, Level.U, s.growth, mul_assoc (2 ^ shield 100),
    shield_eq, shield_eq, shield_eq]
  omega

end Stage
end Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Assemble
