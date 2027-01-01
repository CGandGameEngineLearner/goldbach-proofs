import Conjectures.TriangleLogSaving.Gl06.Directions
import Conjectures.TriangleLogSaving.Gl06.Cube

open Finset Filter Real
open scoped BigOperators Classical Topology
noncomputable section
namespace SpanG

inductive Var
| line
| base (j : Fin 6)
| axis (k : K) (b : Bool)
deriving Fintype, DecidableEq

def vec : Var → V
| .line => ![2,0,0,0,0,0,1,1,1,1,1,1]
| .base j => fun i => if i.val = j.val + 6 then 1 else 0
| .axis k b => ray k b

def slope (k : K) (i : Var) := test k (vec i)
def sample (v : V) (z : Var → ℕ) : V := fun i => v i + ∑ j, vec j i * z j
def valAt (v : V) (k : K) (z : Var → ℕ) := test k (sample v z)

theorem directions : Dir chosen slope := by
  intro k hk
  exact ⟨.axis k false, .axis k true, by simp, rays k hk⟩

theorem along (k : K) : slope k .line = 1 := by
  revert k
  decide +kernel

private theorem shiftSample (v : V) (z : Var → ℕ) (a : Var) (y : ℕ) (i : Fin 12) :
    sample v (repl a z y) i = sample v z i + vec a i * ((y:ℤ)-z a) := by
  unfold sample
  rw [← sub_eq_iff_eq_add', add_sub_add_left_eq_sub, ← sum_sub_distrib,
    sum_eq_single a]
  · simp [repl, mul_sub]
  · intro j _ h
    simp [repl,h]
  · simp

private theorem shiftTest (v w : V) (d : ℤ) (k : K) :
    test k (fun i => v i + w i * d) = test k v + test k w * d := by
  let u : V := fun i => v i + w i * d
  have he (j : Fin 10) : extra u j = extra v j + extra w j * d := by
    fin_cases j <;> simp [extra,diff,D,u] <;> ring
  have hr (j : Fin 10) : row u j = row v j + row w j * d := by
    unfold row
    rw [he]
    unfold X u
    ring
  have ht (j : Fin 11) : tag u j = tag v j + tag w j * d := by
    fin_cases j <;> simp [tag,S,D,u] <;> ring
  change test k u = _
  unfold test
  rw [hr,ht]
  split
  · unfold H u; ring
  · ring

theorem affine (v : V) : Aff (valAt v) slope := by
  intro j z a i
  have eq : sample v (repl a z i) = fun l => sample v z l + vec a l * ((i:ℤ)-z a) :=
    funext (shiftSample v z a i)
  unfold valAt slope
  rw [eq, shiftTest]

theorem move (v : V) (z : Var → ℕ) (j : Fin 6) (y : ℕ) (i : Fin 12) :
    sample v (repl (.base j) z y) i = sample v z i + (if i.val = j.val + 6 then (y:ℤ)-z (.base j) else 0) := by
  rw [shiftSample]
  simp [vec,ite_mul]

private lemma vecBound (j : Var) (i : Fin 12) : |vec j i| ≤ 2 := by
  cases j with
  | line => revert i; decide +kernel
  | base j => simp only [vec]; split <;> norm_num
  | axis k b => exact rayBound k b i


private lemma sumBound {I : Type} [Fintype I] (hc : Fintype.card I = 227)
    {T M : ℕ} (f : I → ℤ) (hf : ∀ j, |f j| ≤ 2) {z : I → ℕ} (hz : z ∈ grid I T M) :
    |∑ j, f j * z j| ≤ 500*(T:ℤ) ∧ (M:ℤ) ∣ ∑ j, f j * z j := by
  rw [inGrid] at hz
  constructor
  · refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _j : I, (2:ℤ)*T := by
        refine sum_le_sum fun j _ => ?_
        rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]
        exact mul_le_mul (hf j) (by exact_mod_cast (hz j).1.le)
          (by positivity) (by norm_num)
      _ ≤ _ := by
        rw [sum_const, card_univ, hc, nsmul_eq_mul]
        omega
  · exact dvd_sum fun j _ => dvd_mul_of_dvd_right (by exact_mod_cast (hz j).2) _

private lemma turnBound {P : Prop} {Q : Fin 12 → Prop} (h : ∀ i, P → Q i) (hz : P) (i : Fin 12) : Q i := h i hz

theorem bounds {T M : ℕ} (v : V) {z : Var → ℕ} : z ∈ grid Var T M → ∀ i : Fin 12,
    |sample v z i - v i| ≤ 500*(T:ℤ) ∧ (M:ℤ) ∣ sample v z i - v i := by
  apply turnBound
  intro i
  rw [sample, add_sub_cancel_left]
  exact @sumBound Var _ (by decide +kernel : Fintype.card Var = 227) T M
    (fun j => vec j i) (fun j => vecBound j i) z

private def omitTags : Finset K := {(3,7),(3,8),(5,7),(5,9),(7,8),(7,9),(9,10)}

theorem tags (v : V) : (univ.image (fun k : K => test k v)).card ≤ 103 := by
  let f := fun k : K => test k v
  have sub : univ.image f ⊆ (univ \ omitTags).image f := by
    intro x hx
    obtain ⟨k,_,rfl⟩ := mem_image.mp hx
    by_cases h : k ∈ omitTags
    · simp only [omitTags,mem_insert,mem_singleton] at h
      rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · refine mem_image.mpr ⟨(2,4), by decide +kernel, ?_⟩
        simp [f,test,row,extra,diff,groupOf,tag]; ring
      · refine mem_image.mpr ⟨(2,3), by decide +kernel, ?_⟩
        simp [f,test,row,extra,diff,groupOf,tag]; ring
      · refine mem_image.mpr ⟨(4,5), by decide +kernel, ?_⟩
        simp [f,test,row,extra,diff,groupOf,tag]; ring
      · refine mem_image.mpr ⟨(4,3), by decide +kernel, ?_⟩
        simp [f,test,row,extra,diff,groupOf,tag]; ring
      · refine mem_image.mpr ⟨(6,5), by decide +kernel, ?_⟩
        simp [f,test,row,extra,diff,groupOf,tag]; ring
      · refine mem_image.mpr ⟨(6,4), by decide +kernel, ?_⟩
        simp [f,test,row,extra,diff,groupOf,tag]; ring
      · refine mem_image.mpr ⟨(8,6), by decide +kernel, ?_⟩
        simp [f,test,row,extra,diff,groupOf,tag]; ring
    exact mem_image.mpr ⟨k,mem_sdiff.mpr ⟨mem_univ _,h⟩,rfl⟩
  exact (card_le_card sub).trans (card_image_le.trans (by decide +kernel))

end SpanG
