import Conjectures.Langlands.GlobalEisensteinRationalityFeAndMaassSelbergV2.Overlap
import Conjectures.Langlands.GlobalEisensteinRationalityFeAndMaassSelbergV2.Iteration

namespace ConstantTerm
open GlobalEis Unfold GlobalSeries AdelicHN
open scoped Classical Matrix
noncomputable section
variable {A : Type} [CommRing A] {m r j : ℕ} {s : Bool}

lemma cross {X Y : Mat (m+m) A} (hx : Block m X) (hy : Block r Y) :
    Shared r (X*Y) ∧ Shared r (Y*X) := by
  constructor
  · intro i k h
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero (fun l _ => ?_)
    by_cases a : i.val < m ∧ m ≤ l.val
    · rw [hy l k (by unfold common at h; omega),mul_zero]
    rw [hx i l a,zero_mul]
  · intro i k h
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero (fun l _ => ?_)
    by_cases a : i.val < r ∧ r ≤ l.val
    · rw [hx l k (by unfold common at h; omega),mul_zero]
    rw [hy i l a,zero_mul]

lemma exchange_rad {x y : Big m A} (hx : x ∈ radical A (m+m) m)
    (hy : y ∈ radical A (m+m) r) : ∃ v ∈ overlap A m r, x*y = v*(y*x) := by
  rw [radical_eq] at hx hy
  obtain ⟨X,hX,rfl⟩ := hx
  obtain ⟨Y,hY,rfl⟩ := hy
  obtain ⟨a,b⟩ := cross hX hY
  have h := a.plus b.neg
  refine ⟨_,h.mem,?_⟩
  apply Units.ext
  let Z := X*Y + -(Y*X)
  change (1+X)*(1+Y) = (1+Z)*((1+Y)*(1+X))
  have hx : Z * X = 0 := h.block.mul_zero hX
  have hy : Z * Y = 0 := h.other.mul_zero hY
  have hz : (1+Z)*(1+Y) = 1 + Y + Z := by
    rw [add_mul,one_mul,mul_add,mul_one,hy,add_zero]
  rw [← mul_assoc,hz,add_mul _ Z,mul_add Z,mul_one,hx,add_zero]
  rw [add_mul,one_mul,mul_add,mul_one,add_mul,one_mul,mul_add,mul_one]
  unfold Z
  abel

lemma split_rad (hr : r < m) (s : Bool) (p : Big m A)
    (hp : p ∈ radical A (m+m) (boxCut m r s)) :
    ∃ v ∈ overlap A m (boxCut m r s), ∃ u ∈ smallRad A m r s, p = v*u := by
  rw [radical_eq] at hp
  obtain ⟨X,hX,rfl⟩ := hp
  let Y := Matrix.of fun i j => if zone m r s i j then X i j else 0
  have hy : Rectangle r s Y := fun i j hn => ite_eq_right hn
  have hz : Shared (boxCut m r s) (X-Y) := by
    intro i j hn
    rw [Matrix.sub_apply,sub_eq_zero]
    change X i j = if zone m r s i j then X i j else 0
    split
    · rfl
    next ht =>
      apply hX
      simp only [zone,boxCut,common] at *
      split_ifs at * <;> omega
  refine ⟨_,hz.mem,_,hy.mem,?_⟩
  rw [show trans hz.block = trans hz.other from Units.ext rfl,trans_add]
  apply Units.ext
  change 1+X = 1+(X-Y+Y)
  rw [sub_add_cancel]

theorem compat (A : Type) [CommRing A] (hr : r < m) (s : Bool) :
    Compatible (radical A (m+m) m) (radical A (m+m) (boxCut m r s)) (smallRad A m r s)
      (overlap A m (boxCut m r s)) := by
  have sub : smallRad A m r s ≤ radical A (m+m) (boxCut m r s) := by
    intro u hu
    obtain ⟨X,hx,rfl⟩ := small_form hu
    rw [radical_eq]
    exact ⟨X,hx.block,rfl⟩
  exact ⟨radicals_commute,radicals_commute,inf_le_left,inf_le_right,sub,
    split_rad hr s,fun _ hx _ hy => exchange_rad hx (sub hy)⟩

end
end ConstantTerm