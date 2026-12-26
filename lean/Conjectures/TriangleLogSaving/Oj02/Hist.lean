import Conjectures.TriangleLogSaving.Oj02.HistDef
import Conjectures.TriangleLogSaving.Oj02.Digits
import Conjectures.TriangleLogSaving.Oj02.Sound
namespace OJ.Pack
open Alg

private theorem hist_coeff (is ds : List ℕ) :
    ((is.flatMap (fun i => ds.map (fun d => weight i + d))).map (fun d => base^d)).sum =
      (is.map (fun i => base^weight i)).sum * (ds.map (fun d => base^d)).sum := by
  induction is with
  | nil => simp
  | cons i is ih =>
    rw [List.flatMap_cons,List.map_append,List.sum_append,pack_add,ih,
      List.map_cons,List.sum_cons,add_mul]

theorem hist_packed (n v : ℕ) :
    ((hist n v).map (fun d => base^d)).sum = packed n v := by
  induction n generalizing v with
  | zero => simp [hist,packed]
  | succ n ih =>
    rw [hist,packed]
    generalize starting (pivot v) = ms
    induction ms with
    | nil => rfl
    | cons m ms hm =>
      rw [push,normalize_eq,List.filter_cons]
      split
      · rw [List.flatMap_cons,List.map_append,List.sum_append,hist_coeff,ih,hm,coeff]
      · rw [zero_add,hm]

private theorem flat_bound (xs : List ℕ) (f : ℕ → List ℕ) (a b : ℕ)
    (ha : xs.length ≤ a) (hb : ∀ i, (f i).length ≤ b) :
    (xs.flatMap f).length ≤ a * b := by
  refine Nat.le_trans ?_ (Nat.mul_le_mul_right b ha)
  clear ha
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,add_comm]
    exact Nat.add_le_add ih (hb x)

theorem hist_length (n v : ℕ) : (hist n v).length ≤ (88*6)^n := by
  induction n generalizing v with
  | zero => simp [hist]
  | succ n ih =>
    rw [hist,pow_succ',Nat.mul_assoc]
    apply flat_bound
    · refine (List.length_filter_le _ _).trans ?_
      unfold starting
      exact (List.length_filter_le _ _).trans (by decide +kernel)
    · intro m
      apply flat_bound
      · unfold permit
        exact (List.length_filter_le _ _).trans (by decide)
      · intro i
        rw [List.length_map]
        exact ih _

theorem hist_digit (v d : ℕ) : (packed 6 v / base^d) % base = (hist 6 v).count d := by
  rw [← hist_packed]
  exact digit base (by decide) _ ((hist_length 6 v).trans_lt (by decide)) d

end OJ.Pack
