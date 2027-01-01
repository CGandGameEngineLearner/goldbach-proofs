import Conjectures.LanglandsBridges.V4GlMinusculeCosetsSatakeEigenvalues.Base
namespace Glc
variable {F : Type} [Field F] {O : ValuationSubring F} {p : F} {ord : F → ℤ} {T : Finset F} {n : ℕ}
def diff (b : Mat F n) (i : Fin n) (x : Fin n → F) (j : Fin n) :=
  b i j - ∑ k, x k * b k j

variable (v : Disc O p ord T)
include v
set_option maxHeartbeats 400000 in
theorem Disc.row {b : G F n} (hu : Up b) (hb : Intg O b.val)
    (S : Finset (Fin n)) (hv : ∀ j, j ∉ S → ord (b.val j j) = 0)
    (i : Fin n) (hi : i ∈ S) :
    ∃ x : Fin n → F, (∀ j, if i < j ∧ j ∉ S then x j ∈ T else x j = 0) ∧
      ∀ j, j ∉ S → diff b.val i x j / p ∈ O := by
  have aux (l : ℕ) : ∃ x : Fin n → F, (∀ j : Fin n, l ≤ j.val → x j = 0) ∧
      ∀ j : Fin n, j.val < l →
      (if i < j ∧ j ∉ S then x j ∈ T else x j = 0) ∧
      (j ∉ S → diff b.val i x j / p ∈ O) := by
    induction l with
    | zero => exact ⟨0,fun _ _ => rfl,by intro j hj; omega⟩
    | succ l ih =>
      obtain ⟨x,hz,hx⟩ := ih
      by_cases hl : l < n
      · let j : Fin n := ⟨l,hl⟩
        have jl : j.val = l := rfl
        by_cases h : i < j ∧ j ∉ S
        · have intx (k : Fin n) : x k ∈ O := by
            by_cases hk : k.val < l
            · have ht := (hx k hk).1
              split at ht
              · exact v.intT _ ht
              · simp [ht]
            · simp [hz k (by omega)]
          have dmem : diff b.val i x j ∈ O :=
            O.sub_mem (hb i j) (O.sum_mem (fun k _ => mul_mem (intx k) (hb k j)))
          have inv : (b.val j j)⁻¹ ∈ O :=
            (v.mem _ (inv_ne_zero (hu.nz j))).mpr (by rw [v.oi (hu.nz _),hv _ h.2,neg_zero])
          obtain ⟨t,⟨ht,he⟩,_⟩ := v.rep (diff b.val i x j / b.val j j)
            (by rw [div_eq_mul_inv]; exact mul_mem dmem inv)
          let y (k : Fin n) := x k + if k = j then t else 0
          have dy (k : Fin n) : diff b.val i y k = diff b.val i x k - t * b.val j k := by
            simp [diff,y,add_mul,ite_mul,Finset.sum_add_distrib,sub_sub]
          refine ⟨y,fun k hk => by simp [y,hz k (by omega),show k ≠ j by omega],?_⟩
          intro k hk
          by_cases e : k = j
          · subst k
            refine ⟨by simp [h,y,hz j jl.ge,ht],fun _ => ?_⟩
            rw [dy,show (diff b.val i x j - t * b.val j j) / p =
              (diff b.val i x j / b.val j j - t) / p * b.val j j by
                have hnz := hu.nz j
                have hp := v.nz
                field_simp <;> ring]
            exact mul_mem he (hb _ _)
          rw [dy,hu j k (by omega),mul_zero,sub_zero,show y k = x k by simp [y,e]]
          exact hx k (by omega)
        refine ⟨x,fun k hk => hz k (by omega),?_⟩
        intro k hk
        by_cases e : k = j
        · subst k
          refine ⟨by simp [h,hz j jl.ge],fun hj => ?_⟩
          have ji : j < i := lt_of_le_of_ne (le_of_not_gt fun h' => h ⟨h',hj⟩)
            (by intro e; exact hj (e.symm ▸ hi))
          have zero (a : Fin n) : x a * b.val a j = 0 := by
            by_cases ha : a.val < l
            · have e := (hx a ha).1
              rw [if_neg (by intro he; omega)] at e
              rw [e,zero_mul]
            · rw [hz a (by omega),zero_mul]
          simp [diff,hu i j ji,zero]
        exact hx k (by omega)
      exact ⟨x,fun k hk => hz k (by omega),fun k _ => hx k (by omega)⟩
  obtain ⟨x,_,hx⟩ := aux n
  exact ⟨x,fun j => (hx j j.isLt).1,fun j => (hx j j.isLt).2⟩
end Glc

