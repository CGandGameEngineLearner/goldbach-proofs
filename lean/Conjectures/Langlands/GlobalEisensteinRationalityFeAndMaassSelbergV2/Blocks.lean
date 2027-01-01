import Conjectures.Langlands.GlobalEisensteinRationalityFeAndMaassSelbergV2.Lattices
import Mathlib.LinearAlgebra.Matrix.Reindex

namespace GlobalSeries
open Matrix AdelicHN
open scoped Matrix
noncomputable section
variable {A B : Type} [CommRing A] [CommRing B] {m : ℕ}

abbrev H (m : ℕ) (A : Type) [CommRing A] := GL (Fin m) A
abbrev Big (m : ℕ) (A : Type) [CommRing A] := H (m+m) A
abbrev lo (i : Fin m) := Fin.castAdd m i
abbrev hi (i : Fin m) := Fin.natAdd m i

lemma cases_fin (i : Fin (m+m)) : (∃ j : Fin m, i = lo j) ∨ (∃ j : Fin m, i = hi j) := by
  by_cases h : i.val < m
  · exact Or.inl ⟨⟨i.val,h⟩,rfl⟩
  · exact Or.inr ⟨⟨i.val-m,by omega⟩,Fin.ext (show i.val = m + (i.val - m) by omega)⟩

def block (a b c d : Mat m A) : Mat (m+m) A :=
  reindexAlgEquiv A A finSumFinEquiv (fromBlocks a b c d)

lemma block_mul (a b c d e f g h : Mat m A) :
    block a b c d * block e f g h =
    block (a*e+b*g) (a*f+b*h) (c*e+d*g) (c*f+d*h) := by
  unfold block
  rw [← map_mul,fromBlocks_multiply]

lemma block_one : block (1 : Mat m A) 0 0 1 = 1 := by
  unfold block
  rw [fromBlocks_one,map_one]

lemma det_block (a b d : Mat m A) : (block a b 0 d).det = a.det * d.det := by
  change (reindex finSumFinEquiv finSumFinEquiv (fromBlocks a b 0 d)).det = _
  rw [det_reindex_self,det_fromBlocks_zero₂₁]

lemma bll (a b c d : Mat m A) (i j : Fin m) : block a b c d (lo i) (lo j) = a i j := by
  change fromBlocks a b c d (finSumFinEquiv.symm (lo i)) (finSumFinEquiv.symm (lo j)) = _
  simp [lo]

lemma blh (a b c d : Mat m A) (i j : Fin m) : block a b c d (lo i) (hi j) = b i j := by
  change fromBlocks a b c d (finSumFinEquiv.symm (lo i)) (finSumFinEquiv.symm (hi j)) = _
  simp only [lo,hi,finSumFinEquiv_symm_apply_castAdd,finSumFinEquiv_symm_apply_natAdd]; rfl

lemma bhl (a b c d : Mat m A) (i j : Fin m) : block a b c d (hi i) (lo j) = c i j := by
  change fromBlocks a b c d (finSumFinEquiv.symm (hi i)) (finSumFinEquiv.symm (lo j)) = _
  simp only [lo,hi,finSumFinEquiv_symm_apply_castAdd,finSumFinEquiv_symm_apply_natAdd]; rfl

lemma bhh (a b c d : Mat m A) (i j : Fin m) : block a b c d (hi i) (hi j) = d i j := by
  change fromBlocks a b c d (finSumFinEquiv.symm (hi i)) (finSumFinEquiv.symm (hi j)) = _
  simp only [hi,finSumFinEquiv_symm_apply_natAdd]; rfl

def pair (a b : H m A) : Big m A :=
  ⟨block a.val 0 0 b.val,block a.inv 0 0 b.inv,
    by rw [block_mul]; simp [block_one],
    by rw [block_mul]; simp [block_one]⟩

lemma pair_mul (a b c d : H m A) : pair a b * pair c d = pair (a*c) (b*d) := by
  apply Units.ext
  change block a.val 0 0 b.val * block c.val 0 0 d.val = block (a.val*c.val) 0 0 (b.val*d.val)
  rw [block_mul]
  simp

lemma pair_one : pair (1 : H m A) 1 = 1 := Units.ext block_one

def combine : H m A × H m A →* Big m A where
  toFun p := pair p.1 p.2
  map_one' := pair_one
  map_mul' _ _ := (pair_mul ..).symm

lemma map_pair (φ : A →+* B) (a b : H m A) :
    GeneralLinearGroup.map φ (pair a b) =
      pair (GeneralLinearGroup.map φ a) (GeneralLinearGroup.map φ b) := by
  apply Units.ext
  change (block a.val 0 0 b.val).map φ = block (a.val.map φ) 0 0 (b.val.map φ)
  ext i j
  rcases cases_fin i with ⟨i,rfl⟩ | ⟨i,rfl⟩ <;> rcases cases_fin j with ⟨j,rfl⟩ | ⟨j,rfl⟩ <;>
    simp only [Matrix.map_apply,bll,blh,bhl,bhh,Matrix.zero_apply,map_zero]

def Levi (m : ℕ) (A : Type) [CommRing A] : Subgroup (Big m A) :=
  Subgroup.closure {g | ∀ i j : Fin (m+m),
    (i.val < m ∧ m ≤ j.val) ∨ (m ≤ i.val ∧ j.val < m) → g.val i j = 0}

def Para (m : ℕ) (A : Type) [CommRing A] : Subgroup (Big m A) :=
  Subgroup.closure {g | ∀ i j : Fin (m+m), m ≤ i.val → j.val < m → g.val i j = 0}

lemma pair_mem (a b : H m A) : pair a b ∈ Levi m A := by
  apply Subgroup.subset_closure
  intro i j hij
  change block a.val 0 0 b.val i j = 0
  rcases cases_fin i with ⟨i,rfl⟩ | ⟨i,rfl⟩ <;> rcases cases_fin j with ⟨j,rfl⟩ | ⟨j,rfl⟩ <;>
    simp only [bll,blh,bhl,bhh,Matrix.zero_apply] <;>
    simp only [lo,hi,Fin.val_castAdd,Fin.val_natAdd] at hij <;> omega

lemma levi_le : Levi m A ≤ Para m A := by
  unfold Levi
  rw [Subgroup.closure_le]
  intro g hg
  exact Subgroup.subset_closure (fun i j h k => hg i j (.inr ⟨h,k⟩))

lemma levi_split {g : Big m A} (h : g ∈ Levi m A) : ∃ a b : H m A, g = pair a b := by
  suffices he : Levi m A ≤ (combine (m := m) (A := A)).range by
    obtain ⟨⟨a,b⟩,rfl⟩ := he h
    exact ⟨a,b,rfl⟩
  unfold Levi
  rw [Subgroup.closure_le]
  intro x hx
  let a := Matrix.of (fun i j : Fin m => x.val (lo i) (lo j))
  let b := Matrix.of (fun i j : Fin m => x.val (hi i) (hi j))
  have e : x.val = block a 0 0 b := by
    ext i j
    rcases cases_fin i with ⟨i,rfl⟩ | ⟨i,rfl⟩ <;> rcases cases_fin j with ⟨j,rfl⟩ | ⟨j,rfl⟩
    · rw [bll]; rfl
    · rw [blh]; exact hx _ _ (.inl ⟨i.isLt,Nat.le_add_right _ _⟩)
    · rw [bhl]; exact hx _ _ (.inr ⟨Nat.le_add_right _ _,j.isLt⟩)
    · rw [bhh]; rfl
  have hh : IsUnit x.val.det := (GeneralLinearGroup.det x).isUnit
  rw [e,det_block,IsUnit.mul_iff] at hh
  exact ⟨(GeneralLinearGroup.mk'' a hh.1, GeneralLinearGroup.mk'' b hh.2),Units.ext e.symm⟩

lemma unipotent {g : Big m A} (h : g ∈ radical A (m+m) m) :
    ∃ X : Mat m A, g.val = block 1 X 0 1 := by
  rw [radical_eq] at h
  obtain ⟨Y,hy,rfl⟩ := h
  refine ⟨Matrix.of (fun i j : Fin m => Y (lo i) (hi j)),?_⟩
  change 1 + Y = _
  rw [← block_one]
  ext i j
  rcases cases_fin i with ⟨i,rfl⟩ | ⟨i,rfl⟩ <;> rcases cases_fin j with ⟨j,rfl⟩ | ⟨j,rfl⟩ <;>
    simp only [Matrix.add_apply,bll,bhl,blh,bhh,Matrix.zero_apply,zero_add,Matrix.of_apply]
  all_goals rw [hy _ _ (by simp only [lo,hi,Fin.val_castAdd,Fin.val_natAdd]; omega)]
  all_goals exact add_zero _

lemma radical_mem {g : Big m A} {X : Mat m A} (h : g.val = block 1 X 0 1) :
    g ∈ radical A (m+m) m := by
  apply Subgroup.subset_closure
  constructor
  · intro i
    rcases cases_fin i with ⟨i,rfl⟩ | ⟨i,rfl⟩ <;> rw [h] <;> simp only [bll,bhh,one_apply_eq]
  · intro i j hn hb
    rw [h]
    rcases cases_fin i with ⟨i,rfl⟩ | ⟨i,rfl⟩ <;> rcases cases_fin j with ⟨j,rfl⟩ | ⟨j,rfl⟩
    · rw [bll,one_apply_ne (fun e => hn (congrArg lo e))]
    · exact (hb ⟨i.isLt,Nat.le_add_right _ _⟩).elim
    · rw [bhl]; rfl
    · rw [bhh,one_apply_ne (fun e => hn (congrArg hi e))]

lemma pair_conj (a b : H m A) {u : Big m A} (hu : u ∈ radical A (m+m) m) :
    pair a b * u * (pair a b)⁻¹ ∈ radical A (m+m) m := by
  obtain ⟨X,hX⟩ := unipotent hu
  apply radical_mem (X := a.val * X * b.inv)
  change block a.val 0 0 b.val * u.val * block a.inv 0 0 b.inv = _
  rw [hX,block_mul,block_mul]
  simp

def rows (g : Big m A) : Matrix (Fin m) (Fin (m+m)) A := Matrix.of fun i j => g.val (hi i) j

lemma rows_mul (x y : Big m A) : rows (x*y) = rows x * y.val := by
  ext i j
  rfl

lemma rows_block {x : Big m A} {a b d : Mat m A} (hx : x.val = block a b 0 d)
    (y : Big m A) : rows (x*y) = d * rows y := by
  ext i j
  rw [rows_mul,Matrix.mul_apply,Fin.sum_univ_add,Matrix.mul_apply]
  simp only [rows,of_apply,hx,bhl,bhh,Matrix.zero_apply,zero_mul,Finset.sum_const_zero,zero_add,hi]

lemma rows_pair (a b : H m A) (y : Big m A) : rows (pair a b * y) = b.val * rows y :=
  rows_block (a := a.val) (b := 0) (d := b.val) rfl y

lemma rows_radical {x : Big m A} (hx : x ∈ radical A (m+m) m) (y : Big m A) :
    rows (x*y) = rows y := by
  obtain ⟨X,h⟩ := unipotent hx
  rw [rows_block h, Matrix.one_mul]

lemma rows_eq {x y : Big m A} (h : rows x = rows y) : x * y⁻¹ ∈ Para m A := by
  have hh : rows (x*y⁻¹) = rows (1 : Big m A) := by
    rw [rows_mul,h,← rows_mul,mul_inv_cancel]
  apply Subgroup.subset_closure
  intro i j hi' hj
  rcases cases_fin i with ⟨i,rfl⟩ | ⟨i,rfl⟩
  · exact (Nat.not_le.mpr i.isLt hi').elim
  have e := congrFun (congrFun hh i) j
  exact e.trans (one_apply_ne (fun he => by rw [← he] at hj; exact Nat.not_le.mpr hj hi'))

end
end GlobalSeries
