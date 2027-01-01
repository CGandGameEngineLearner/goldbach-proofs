import Conjectures.LanglandsBridges.V4GlMinusculeCosetsSatakeEigenvalues.Sphere
namespace Glc

variable {F : Type} [Field F] {O : ValuationSubring F} {p : F} {ord : F → ℤ} {T : Finset F} {n : ℕ}
theorem Disc.uniqueCell (v : Disc O p ord T) {S U : Finset (Fin n)} {a b : G F n}
    (ha : Cell p T S a) (hb : Cell p T U b) (hk : K O (a⁻¹*b)) : a = b := by
  have up {Q : Finset (Fin n)} {x : G F n} (h : Cell p T Q x) : Up x := by
    intro i j hji
    simpa only [not_lt.mpr hji.le, false_and, if_false] using h.2 i j hji.ne'
  have su : S = U := by
    ext i
    have eq := v.equal (up ha) (up hb) hk i
    rw [ha.1,hb.1] at eq
    by_cases hs : i ∈ S <;> by_cases hu : i ∈ U <;> simp [idx,hs,hu,v.o1,v.op] at eq ⊢
  subst U
  let k := a⁻¹*b
  have e (i j : Fin n) : b.val i j = ∑ l, a.val i l * k.val l j := by
    rw [← Matrix.mul_apply,← Units.val_mul,show a*k=b by unfold k; group]
  have row {x : G F n} (h : Cell p T S x) (i j : Fin n) (hi : i ∉ S) :
      x.val i j = if i = j then 1 else 0 := by
    by_cases h' : i = j
    · subst j; simp [h.1,idx,hi]
    · simpa [hi,h'] using h.2 i j h'
  have kr (i j : Fin n) (hi : i ∉ S) : k.val i j = if i = j then 1 else 0 := by
    have z := e i j
    rw [row hb i j hi] at z
    simpa [fun t => row ha i t hi] using z.symm
  apply Units.ext
  ext i j
  by_cases hij : i = j
  · subst j; rw [ha.1,hb.1]
  have ha' := ha.2 i j hij
  have hb' := hb.2 i j hij
  by_cases h : i < j ∧ i ∈ S ∧ j ∉ S
  · rw [if_pos h] at ha' hb'
    have z : b.val i j = p * k.val i j + a.val i j := by
      rw [e,Finset.sum_eq_add i j hij]
      · rw [ha.1,idx,if_pos h.2.1,kr _ _ h.2.2,if_pos rfl,mul_one]
      · rintro l _ ⟨hli,hlj⟩
        by_cases hl : l ∈ S
        · have q := ha.2 i l hli.symm
          rw [if_neg (by simp [hl])] at q
          rw [q,zero_mul]
        · rw [kr _ _ hl,if_neg hlj,mul_zero]
      · simp
      · simp
    apply (v.rep (b.val i j) (v.intT _ hb')).unique
    · refine ⟨ha',?_⟩
      rw [z,add_sub_cancel_right,mul_div_cancel_left₀ _ v.nz]
      exact (hk i j).1
    · exact ⟨hb',by simp⟩
  · rw [if_neg h] at ha' hb'
    rw [ha',hb']

end Glc