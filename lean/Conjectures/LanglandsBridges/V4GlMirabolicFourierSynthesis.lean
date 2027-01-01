import Mathlib

/- Adapted from goldbach-proofs, Apache-2.0, @bangbangcow, cfae7ddcc4,
Conjectures.LanglandsBridges.V4SlAdelicMirabolicGenericity.
Base, Col, Conj, Avg, Mean, Layer, Good, Unique, Add and Val are combined here.
Change records extra entries, Test needs only rational unipotent invariance.
Compact representatives use Fourier. The recovery recursion adapts Solve.
The section induction and synthesis argument below use these helpers. -/
section

open Matrix
namespace MG
abbrev Mat (A : Type) (n : ℕ) := Matrix (Fin n) (Fin n) A
abbrev G (A : Type) [CommRing A] (n : ℕ) := (Mat A n)ˣ
variable {A : Type} [CommRing A] {n : ℕ}
def N (g : G A n) := ∀ i h : Fin n, h ≤ i → g.val i h = (1 : Mat A n) i h
def R (r : ℕ) (g : G A n) := ∀ i h : Fin n,
    (r ≤ i.val ∨ h.val < r) → g.val i h = (1 : Mat A n) i h
def Rat (F : Type) [Field F] [Algebra F A] (g : G A n) :=
  ∀ i h, g.val i h ∈ Set.range (algebraMap F A)
def Layer (r s : ℕ) (g : G A n) := N g ∧ ∀ i j : Fin n,
    j.val < r ∨ (j.val = r ∧ s ≤ i.val) → g.val i j = (1 : Mat A n) i j
abbrev T (r : ℕ) (g : G A n) := Layer r 0 g
def Rows (r : ℕ) (g : G A n) := ∀ i j : Fin n, r ≤ i.val → g.val i j = (1 : Mat A n) i j
def tag (j : Fin n) (i : Fin j.val) : Fin n := ⟨i.val,by omega⟩
def pad (j : Fin n) (x : Fin j.val → A) (i : Fin n) : A :=
  if h : i.val < j.val then x ⟨i.val,h⟩ else 0
def Cmat (j : Fin n) (x : Fin j.val → A) : Mat A n :=
  1 + vecMulVec (pad j x) (Pi.single j 1)
def col (j : Fin n) (x : Fin j.val → A) : G A n :=
  ⟨Cmat j x, Cmat j (-x), by
    unfold Cmat
    rw [add_mul,one_mul,mul_add,mul_one,vecMulVec_mul_vecMulVec,
      single_dotProduct,show pad j (-x) j = 0 by simp [pad],mul_zero,zero_smul,
      vecMulVec_zero,show pad j (-x) = -pad j x by funext i; simp [pad];split <;> simp,
      Matrix.neg_vecMulVec]
    abel, by
    unfold Cmat
    rw [add_mul,one_mul,mul_add,mul_one,vecMulVec_mul_vecMulVec,
      single_dotProduct,show pad j x j = 0 by simp [pad],mul_zero,zero_smul,
      vecMulVec_zero,show pad j (-x) = -pad j x by funext i; simp [pad];split <;> simp,
      Matrix.neg_vecMulVec]
    abel⟩
def root (j : Fin n) (i : Fin j.val) (x : A) := col j (Pi.single i x)
def adj (r : ℕ) (x : G A n) := ∑ i : Fin n, ∑ h : Fin n,
    if i.val + 1 = h.val ∧ r ≤ h.val then x.val i h else 0
def avg {H : Type} [Group H] (S : H → Prop) (μ : (H → ℂ) →ₗ[ℂ] ℂ) :=
  μ (fun _ => 1) = 1 ∧ (∀ f, (∀ g, S g → f g = 0) → μ f = 0) ∧
    (∀ u, S u → ∀ f, μ (fun x => f (x*u)) = μ f)
end MG
end

section

open Matrix
namespace MG
variable {A : Type} [CommRing A] {n : ℕ}

theorem oneN : N (1 : G A n) := by intros i j _; rfl

theorem colVal (j : Fin n) (x : Fin j.val → A) (i h : Fin n) :
    (col j x).val i h = (1 : Mat A n) i h + if h = j then pad j x i else 0 := by
  change (Cmat j x) i h = _
  simp [Cmat,vecMulVec_apply,Pi.single_apply]

theorem colN (j : Fin n) (x : Fin j.val → A) : N (col j x) := by
  intro i h hle
  rw [colVal]
  by_cases hh : h = j
  · subst h; simp [pad, show ¬ i.val < j.val by omega]
  simp [hh]

theorem colZero (j : Fin n) : col j (0 : Fin j.val → A) = 1 := by
  apply Units.ext; ext i h
  rw [colVal]
  simp [pad]

theorem colAdd (j : Fin n) (x y : Fin j.val → A) : col j (x+y) = col j x * col j y := by
  apply Units.ext
  change Cmat _ _ = Cmat _ _ * Cmat _ _
  unfold Cmat
  rw [add_mul,one_mul,mul_add,mul_one,vecMulVec_mul_vecMulVec,
    single_dotProduct,show pad j y j = 0 by simp [pad],mul_zero,zero_smul,
    vecMulVec_zero,show pad j (x+y) = pad j x + pad j y by funext i; simp [pad];split <;> simp,
    Matrix.add_vecMulVec]
  abel

theorem colAdj (j : Fin n) (x : Fin j.val → A) (r : ℕ) (hj : 0 < j.val) :
    adj r (col j x) = if r ≤ j.val then x ⟨j.val-1,by omega⟩ else 0 := by
  let i : Fin n := ⟨j.val-1,by omega⟩
  have iv : i.val = j.val-1 := rfl
  unfold adj
  rw [Finset.sum_eq_single i,Finset.sum_eq_single j]
  · have hij : i ≠ j := by omega
    have hs : i.val + 1 = j.val := by omega
    simp [hs, colVal,one_apply,hij,pad,i, show j.val-1<j.val by omega, show j.val-1≠j.val by omega]
  · intro t _ ht
    split
    · rename_i h
      simp [colVal, ht,one_apply, show i ≠ t by omega]
    · rfl
  · simp
  · intro t _ ht
    apply Finset.sum_eq_zero
    intro u _
    split
    · rename_i h
      simp [colVal, one_apply, show t ≠ u by omega, show u ≠ j by omega]
    · rfl
  · simp

theorem colRows (j : Fin n) (x : Fin j.val → A) : Rows j.val (col j x) := by
  intro i h hi
  simp [colVal,pad,show ¬ i.val < j.val by omega]

theorem colRat (F : Type) [Field F] [Algebra F A] (j : Fin n) (x : Fin j.val → F) :
    Rat F (col j (fun i => algebraMap F A (x i))) := by
  intro i h
  refine ⟨(col j x).val i h,?_⟩
  simp only [colVal,one_apply,pad,map_add]
  by_cases e : i = h <;> split_ifs <;> simp [Mat,Matrix.one_apply,e]

theorem rootVal (j : Fin n) (i : Fin j.val) (x : A) :
    (root j i x).val = 1 + Matrix.single (tag j i) j x := by
  ext a b
  rw [root,colVal, Matrix.add_apply]
  congr 1
  by_cases ha : a = tag j i
  · subst a
    simp [Matrix.single_apply,pad,tag,eq_comm]
  · have hne : a.val ≠ i.val := by intro h; exact ha (Fin.ext h)
    simp [Matrix.single_apply, ha,Ne.symm ha,pad,Pi.single_apply, Fin.ext_iff,hne,hne.symm]

theorem colCont [TopologicalSpace A] [IsTopologicalRing A] (j : Fin n) :
    Continuous (fun x : Fin j.val → A => (col j x).val) := by
  refine continuous_pi fun i => continuous_pi fun t => ?_
  simp only [colVal,pad]
  split_ifs <;> fun_prop

end MG
end

section
namespace MG
open Matrix
variable {A : Type} [CommRing A] {n : ℕ}

private theorem entry (x y : G A n) (i j : Fin n)
    (h : ∀ k, x.val i k = (1 : Mat A n) i k ∨ y.val k j = (1 : Mat A n) k j) :
    (x*y).val i j = x.val i j + y.val i j - (1 : Mat A n) i j := by
  have eq : ((x.val-1)*(y.val-1)) i j = 0 := by
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro k _
    simp only [Matrix.sub_apply]
    rcases h k with t|t <;> rw [t] <;> simp
  rw [sub_mul,mul_sub,one_mul,mul_one,Matrix.sub_apply,Matrix.sub_apply,Matrix.sub_apply] at eq
  rw [Units.val_mul]
  linear_combination eq

theorem mulN {x y : G A n} (hx : N x) (hy : N y) : N (x*y) := by
  intro i j h
  rw [entry x y i j (fun k => (le_total k i).imp (hx i k) (fun e => hy k j (h.trans e))),
    hx i j h,hy i j h,add_sub_cancel_right]

theorem mulAdj (r : ℕ) {x y : G A n} (hx : N x) (hy : N y) :
    adj r (x*y) = adj r x + adj r y := by
  unfold adj
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  split
  next h =>
    rw [entry x y i j (fun k => (show k ≤ i ∨ j ≤ k by omega).imp (hx i k) (hy k j)),
      Matrix.one_apply_ne (show i ≠ j by omega),sub_zero]
  next => simp

theorem invN {x : G A n} (hx : N x) : N x⁻¹ := by
  letI := x.invertible
  have tx : x.val.BlockTriangular id := by
    intro i j h
    change j < i at h
    rw [hx i j h.le,Matrix.one_apply_ne (ne_of_gt h)]
  have ty : (x⁻¹).val.BlockTriangular id := by
    rw [Matrix.coe_units_inv]
    exact Matrix.blockTriangular_inv_of_blockTriangular tx
  intro i j h
  have he : (x*x⁻¹).val i j = x.val i j + (x⁻¹).val i j - (1 : Mat A n) i j := by
    apply entry
    intro k
    rcases le_or_gt k i with e|e
    · exact Or.inl (hx i k e)
    · have t := h.trans_lt e
      exact Or.inr ((ty (show id j < id k from t)).trans (Matrix.one_apply_ne (ne_of_gt t)).symm)
  rw [mul_inv_cancel,Units.val_one,hx i j h,add_comm,add_sub_cancel_right] at he
  exact he.symm

theorem conj (r : ℕ) (h : G A n) (hh : Rows r h) (hi : Rows r h⁻¹)
    (x : G A n) (hx : T r x) : T r (h*x*h⁻¹) ∧ adj (r+1) (h*x*h⁻¹) = adj (r+1) x := by
  have e (i j : Fin n) (eij : j.val ≤ r ∨ j ≤ i) :
      (h*x).val i j = h.val i j := by
    have hxj : x.val i j = (1 : Mat A n) i j := by
      rcases eij with t|t
      · exact hx.2 i j (by omega)
      · exact hx.1 i j t
    rw [entry h x i j,hxj,add_sub_cancel_right]
    intro k
    by_cases hk : r ≤ i.val
    · exact Or.inl (hh i k hk)
    · exact Or.inr (hx.2 k j (by omega))
  have small (i j : Fin n) (eij : j.val ≤ r ∨ j ≤ i) :
      (h*x*h⁻¹).val i j = (1 : Mat A n) i j := by
    change ((h*x).val * (h⁻¹).val) i j = _
    have eq : (1 : Mat A n) = h.val * (h⁻¹).val := h.val_inv.symm
    rw [eq, Matrix.mul_apply, Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro k _
    by_cases ht : k.val ≤ r ∨ k ≤ i
    · rw [e i k ht]
    · rw [hi k j (by omega),Matrix.one_apply_ne (show k ≠ j by omega),mul_zero,mul_zero]
  have big (i j : Fin n) (hir : r ≤ i.val) :
      (h*x*h⁻¹).val i j = x.val i j := by
    rw [entry (h*x) h⁻¹ i j,hi i j hir,add_sub_cancel_right,
      entry h x i j (fun k => Or.inl (hh i k hir)), hh i j hir,add_comm,add_sub_cancel_right]
    intro k
    by_cases ht : r ≤ k.val
    · exact Or.inr (hi k j ht)
    · exact Or.inl ((e i k (by omega)).trans (hh i k hir))
  refine ⟨⟨fun i j hij => small i j (.inr hij),fun i j hij => small i j (.inl (by omega))⟩,?_⟩
  unfold adj
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  split
  · exact big i j (by omega)
  · rfl
end MG
end

section

namespace MG
open Matrix
variable {A F : Type} [CommRing A] [Field F] [Algebra F A] {n : ℕ}
variable {g h : G A n} {r : ℕ}

theorem ratOne : Rat F (1 : G A n) := by
  intro i j
  by_cases h : i = j
  · exact ⟨1,by simp [Matrix.one_apply,h]⟩
  exact ⟨0,by simp [Matrix.one_apply,h]⟩

theorem rowsOne : Rows r (1 : G A n) := fun _ _ _ => rfl

theorem ratMul (a : Rat F g) (b : Rat F h) : Rat F (g*h) := by
  intro i j
  choose x hx using a i
  choose y hy using fun k => b k j
  exact ⟨∑ k, x k * y k,by simp [map_sum,hx,hy,Matrix.mul_apply]⟩

theorem ratInv [Nontrivial A] (a : Rat F g) : Rat F g⁻¹ := by
  choose x hx using a
  let X : Mat F n := Matrix.of x
  let J : Mat F n →+* Mat A n := (algebraMap F A).mapMatrix
  have e : J X = g.val := by ext i j; exact hx i j
  have d : IsUnit (J X).det := (Matrix.isUnit_iff_isUnit_det _).mp (by rw [e]; exact g.isUnit)
  have dx : X.det ≠ 0 := by
    intro h
    apply d.ne_zero
    change ((algebraMap F A).mapMatrix X).det = 0
    rw [← RingHom.map_det,h,map_zero]
  have em : g.val * J X⁻¹ = 1 := by
    rw [← e,← map_mul,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr dx),map_one]
  have inv : J X⁻¹ = (g⁻¹).val := by
    calc
      _ = (g⁻¹).val * (g.val * J X⁻¹) := by rw [← mul_assoc,Units.inv_mul,one_mul]
      _ = _ := by rw [em,mul_one]
  intro i j
  exact ⟨X⁻¹ i j,congrArg (fun m : Mat A n => m i j) inv⟩

theorem rowsMul (a : Rows r g) (b : Rows r h) : Rows r (g*h) := by
  intro i j hi
  simp [Matrix.mul_apply, fun k => a i k hi, Matrix.one_apply, b i j hi]

/- Adapted invRow from V4SlAdelicMirabolicGenericity.Change,
   goldbach-proofs cfae7ddcc4 by bangbangcow, Apache-2.0. -/
theorem rowsInv (a : Rows r g) : Rows r g⁻¹ := by
  intro i l hi
  have e : (g.val * (g⁻¹).val) i l = (g⁻¹).val i l := by
    simp [Matrix.mul_apply, fun b => a i b hi,Matrix.one_apply]
  rw [Units.mul_inv] at e
  exact e.symm
end MG

namespace MG
open Matrix
variable {A F : Type} [CommRing A] [Nontrivial A] [Field F] [Algebra F A] {n : ℕ}
theorem rowSplit {r : Fin n} {g h : G A n} (rg : Rat F g) (rh : Rat F h)
    (sg : Rows (r.val+1) g) (sh : Rows (r.val+1) h)
    (eq : ∀ j : Fin n, j.val ≤ r.val → g.val r j = h.val r j) :
    ∃ u v, Rat F u ∧ N u ∧ Rat F v ∧ Rows r.val v ∧ g = u*v*h := by
  classical
  let D : Mat A n := Matrix.of fun i j => if i=r then g.val r j - h.val r j else 0
  have dz (i j : Fin n) (hj : j ≤ i) : D i j = 0 := by
    by_cases hi : i = r
    · subst i; simp [D,eq j hj]
    simp [D,hi]
  have dd : D*D = 0 := by
    ext i j
    rw [Matrix.mul_apply,Matrix.zero_apply]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : k = r
    · subst k; simp [D,eq r le_rfl]
    simp [D,hk]
  let u : G A n := ⟨1+D,1-D,
    by rw [mul_sub,mul_one,add_mul,one_mul,dd]; abel,
    by rw [mul_add,mul_one,sub_mul,one_mul,dd]; abel⟩
  have ru : Rat F u := by
    intro i j
    obtain ⟨x,hx⟩ := ratOne (F:=F) (A:=A) i j
    obtain ⟨y,hy⟩ := rg r j
    obtain ⟨z,hz⟩ := rh r j
    exact ⟨x + if i = r then y-z else 0,by
      split <;> rename_i hi <;> simp [u,D,hi,hx,hy,hz]⟩
  have nu : N u := fun i j hj => by
    change (1+D : Mat A n) i j = _
    rw [Matrix.add_apply,dz i j hj,add_zero]
  let v := u⁻¹*g*h⁻¹
  have good (i j : Fin n) (hi : r.val ≤ i.val) : (u⁻¹*g).val i j = h.val i j := by
    change ((1-D)*g.val) i j = _
    rw [sub_mul,one_mul,Matrix.sub_apply]
    have e : (D*g.val) i j = D i j := by
      conv => rhs; rw [← Matrix.mul_one D]
      rw [Matrix.mul_apply,Matrix.mul_apply]
      apply Finset.sum_congr rfl
      intro k _
      by_cases hk : r.val < k.val
      · rw [sg k j hk]
      rw [dz i k (by omega),zero_mul,zero_mul]
    rw [e]
    by_cases ii : i = r
    · subst i; simp [D]
    have lt : r.val+1 ≤ i.val := by omega
    simp [D,ii,sg i j lt,sh i j lt]
  have sv : Rows r.val v := by
    intro i j hi
    calc
      _ = (h.val * (h⁻¹).val) i j := by
        simp only [v,Units.val_mul,Matrix.mul_apply]
        apply Finset.sum_congr rfl
        intro k _
        exact congrArg (· * (h⁻¹).val k j) (good i k hi)
      _ = _ := by rw [Units.mul_inv]
  exact ⟨u,v,ru,nu,ratMul (ratMul (ratInv ru) rg) (ratInv rh),sv,by simp [v,mul_assoc]⟩
end MG
end

section
namespace MG
open Matrix
open scoped Classical
noncomputable section
variable {A F V : Type} [CommRing A] [Nontrivial A] [Field F] [Algebra F A]
  {n : ℕ} [AddCommGroup V] [Module ℂ V]
def RelG (g h : G A n) := N (g*h⁻¹)
theorem relRefl (g : G A n) : RelG g g := by simp [RelG,oneN]
theorem relSym {g h : G A n} (a : RelG g h) : RelG h g := by
  simpa only [RelG,show (g*h⁻¹)⁻¹ = h*g⁻¹ by group] using invN a
theorem relTrans {g h l : G A n} (a : RelG g h) (b : RelG h l) : RelG g l := by
  simpa only [RelG,mul_assoc,inv_mul_cancel_left] using mulN a b
theorem relMul {g h : G A n} (u : G A n) : RelG (g*u) (h*u) ↔ RelG g h := by
  simp [RelG,mul_assoc]
structure SectionG (F : Type) [Field F] [Algebra F A] (r : ℕ) (X : Type) (s : X → G A n) : Prop where
  ok : ∀ x, Rat F (s x) ∧ Rows r (s x)
  onto : ∀ g, Rat F g → Rows r g → ∃ x, RelG g (s x)
  inj : ∀ x y, RelG (s x) (s y) → x = y
variable {X Y : Type} {s : X → G A n} {r : ℕ}
theorem rightSec (hs : SectionG F r X s) {g : G A n} (hg : Rat F g) (hr : Rows r g) :
    SectionG F r X (fun x => s x * g) := by
  refine ⟨fun x => ⟨ratMul (hs.ok x).1 hg, rowsMul (hs.ok x).2 hr⟩,?_,
    fun x y h => hs.inj _ _ ((relMul g).mp h)⟩
  intro t ht htr
  obtain ⟨x,hx⟩ := hs.onto _ (ratMul ht (ratInv hg)) (rowsMul htr (rowsInv hr))
  exact ⟨x,by simpa using (relMul g).mpr hx⟩
theorem equivSec (hs : SectionG F r X s) {t : Y → G A n} (ht : SectionG F r Y t) :
    ∃ e : X ≃ Y, ∀ x, RelG (s x) (t (e x)) := by
  choose f hf using fun x => ht.onto _ (hs.ok x).1 (hs.ok x).2
  choose g hg using fun y => hs.onto _ (ht.ok y).1 (ht.ok y).2
  exact ⟨⟨f,g,fun x => hs.inj _ _ (relSym (relTrans (hf x) (hg _))),
    fun y => ht.inj _ _ (relSym (relTrans (hg y) (hf _)))⟩,hf⟩
variable (ψ : A → ℂˣ) (π : Representation ℂ (G A n) V) (W : V →ₗ[ℂ] ℂ)
def ValW (s : X → G A n) (v : V) (x : X) := W (π (s x) v)
def SumW (s : X → G A n) (v : V) := ∑ᶠ x, ValW π W s v x
variable (hj : ∀ x : A, (∀ a : F, ψ (algebraMap F A a * x) = 1) ↔ x ∈ Set.range (algebraMap F A))
    (hw : ∀ u, N u → ∀ v, W (π u v) = (ψ (adj 1 u) : ℂ) * W v)
include hj hw in
theorem sameW {g h : G A n} (hg : Rat F g) (hh : Rat F h) (hr : RelG g h) (v : V) :
    W (π g v) = W (π h v) := by
  have hh' : adj 1 (g*h⁻¹) ∈ (algebraMap F A).range := by
    apply Subring.sum_mem
    intro i _
    apply Subring.sum_mem
    intro j _
    split
    · exact ratMul hg (ratInv hh) i j
    · exact Subring.zero_mem _
  have hz := (hj _).mpr hh' 1
  simpa only [map_one,one_mul,Units.val_one,← Module.End.mul_apply,← map_mul,inv_mul_cancel_right]
    using (hw _ hr (π h v)).trans (by rw [show ψ (adj 1 (g*h⁻¹)) = 1 by simpa using hz,Units.val_one,one_mul])
include hj hw in
theorem sumSame (hs : SectionG F r X s) {t : Y → G A n} (ht : SectionG F r Y t) (v : V) :
    SumW π W s v = SumW π W t v := by
  obtain ⟨e,he⟩ := equivSec hs ht
  unfold SumW
  rw [← finsum_comp_equiv e]
  exact finsum_congr fun x => sameW ψ π W hj hw (hs.ok x).1 (ht.ok _).1 (he x) v
end
end MG


end

section

open Matrix
namespace MG

variable {A : Type} [CommRing A] {n : ℕ}

private lemma padTag (j : Fin n) (a : Fin j.val → A) (i : Fin j.val) :
    pad j a (tag j i) = a i := by simp [pad,tag]

private lemma padProd (j : Fin n) (u : Fin n → A) (v : Fin j.val → A) :
    u ⬝ᵥ pad j v = (fun i => u (tag j i)) ⬝ᵥ v := by
  symm
  unfold dotProduct
  refine Finset.sum_of_injOn (tag j) ?_ (fun _ _ => Finset.mem_univ _) ?_ ?_
  · exact fun _ _ _ _ e => Fin.ext (congrArg (fun i : Fin n => i.val) e)
  · intro i _ he
    have hi : ¬ i.val < j.val := fun h => he ⟨⟨i.val,h⟩,Finset.mem_univ _,rfl⟩
    simp [pad,hi]
  · intro t _
    rw [padTag]

private def truncate (j : Fin n) (g : G A n) (x : Fin j.val → A) : Fin j.val → A :=
  fun i => (g.val *ᵥ pad j x) (tag j i)

private lemma invRow {r : ℕ} (g : G A n) (h : Rows r g) : Rows r g⁻¹ := by
  intro i l hi
  have e : (g.val * (g⁻¹).val) i l = (g⁻¹).val i l := by
    simp [Matrix.mul_apply, fun b => h i b hi,Matrix.one_apply]
  rw [Units.mul_inv] at e
  exact e.symm

private lemma padTrunc (j : Fin n) (g : G A n) (h : Rows j.val g) (x : Fin j.val → A) :
    pad j (truncate j g x) = g.val *ᵥ pad j x := by
  funext i
  by_cases hi : i.val < j.val
  · exact padTag j (truncate j g x) ⟨i.val,hi⟩
  have e : g.val i = Pi.single i 1 := by
    funext b
    rw [h i b (not_lt.mp hi),Matrix.one_apply,Pi.single_apply]
    simp [eq_comm]
  rw [Matrix.mulVec,e,single_dotProduct,one_mul]
  simp [pad,hi]

private lemma truncInv (j : Fin n) (g : G A n) (h : Rows j.val g) :
    Function.LeftInverse (truncate j g⁻¹) (truncate j g) := by
  intro x
  funext i
  rw [truncate, padTrunc j g h, mulVec_mulVec, Units.inv_mul,one_mulVec,padTag]

private lemma pivot {F : Type} [Field F] {r : ℕ} (z : Fin r) (a : Fin r → F) (ha : a ≠ 0) :
    ∃ v : Fin r → F, v z = 1 ∧ a ⬝ᵥ v ≠ 0 := by
  by_cases h : a z = 0
  · obtain ⟨i,hi⟩ : ∃ i, a i ≠ 0 := by
      by_contra! e
      exact ha (funext e)
    have ne : z ≠ i := by rintro rfl; contradiction
    refine ⟨Pi.single z 1 + Pi.single i 1,?_,?_⟩
    · rw [Pi.add_apply,Pi.single_eq_of_ne ne,Pi.single_eq_same,add_zero]
    · rw [dotProduct_add, dotProduct_single_one, dotProduct_single_one, h, zero_add]
      exact hi
  exact ⟨Pi.single z 1, Pi.single_eq_same _ _,by rw [dotProduct_single_one]; exact h⟩

theorem changeS {F A : Type} [Field F] [CommRing A] [Algebra F A] {n : ℕ} (j : Fin n)
    (hj : 0 < j.val) (a : Fin j.val → F) (ha : a ≠ 0) :
    ∃ (h : G A n) (f : (Fin j.val → A) ≃+ (Fin j.val → A)), Rat F h ∧
      Rows j.val h ∧ Rows j.val h⁻¹ ∧
      (∀ x, h * col j x = col j (f x) * h) ∧
      (∀ x, f x ⟨j.val-1,by omega⟩ = ∑ i, algebraMap F A (a i) * x i) ∧
      (∀ i : Fin j.val, h.val (tag j ⟨j.val-1,by omega⟩) (tag j i) = algebraMap F A (a i)) ∧
      (∀ (i l : Fin n), l.val+1 < j.val → (∀ hl : l.val < j.val, a ⟨l.val,hl⟩ = 0) →
        h.val i l = (1 : Mat A n) i l) := by
  classical
  let z : Fin j.val := ⟨j.val-1,by omega⟩
  obtain ⟨v,hv,d⟩ := pivot z a ha
  let u := pad j v
  let b := pad j a - Pi.single (tag j z) 1
  let M : Mat F n := 1 + vecMulVec u b
  have hu : u (tag j z) = 1 := (padTag j v z).trans hv
  have hb : pad j a ⬝ᵥ u = a ⬝ᵥ v := by
    rw [show u = pad j v from rfl, padProd j]
    simp only [padTag]
  have hd : M.det ≠ 0 := by
    have e : vecMulVec u b = replicateCol Unit u * replicateRow Unit b := by
      ext i l
      rw [Matrix.vecMulVec_apply, Matrix.mul_apply, Fintype.sum_unique]
      rfl
    rw [show M = 1 + vecMulVec u b from rfl,e,
      Matrix.det_one_add_replicateCol_mul_replicateRow]
    unfold b
    rw [sub_dotProduct,single_dotProduct,hu,one_mul,hb,add_sub_cancel]
    exact d
  let g : G F n := Matrix.GeneralLinearGroup.mkOfDetNeZero M hd
  let h : G A n := Units.map (algebraMap F A).mapMatrix.toMonoidHom g
  have hm (i l : Fin n) : h.val i l = algebraMap F A (M i l) := rfl
  have hrow : Rows j.val h := by
    intro i l hi
    rw [hm]
    change algebraMap F A ((1 + vecMulVec u b) i l) = _
    rw [Matrix.add_apply, Matrix.vecMulVec_apply, show u i = 0 by simp [u,pad,not_lt.mpr hi],
      zero_mul, add_zero]
    by_cases eq : i = l <;> simp [Matrix.one_apply,eq]
  let f : (Fin j.val → A) ≃+ (Fin j.val → A) :=
    { toFun := truncate j h
      invFun := truncate j h⁻¹
      left_inv := truncInv j h hrow
      right_inv := by
        intro x
        simpa only [inv_inv] using truncInv j h⁻¹ (invRow h hrow) x
      map_add' := by
        intro x y
        have e : pad j (x+y) = pad j x + pad j y := by
          funext i
          simp only [pad,Pi.add_apply]
          split <;> simp
        funext i
        rw [truncate,e,mulVec_add,Pi.add_apply]
        rfl }
  have rowEq (i : Fin j.val) : h.val (tag j z) (tag j i) = algebraMap F A (a i) := by
    rw [hm]
    congr 1
    rw [show M = 1 + vecMulVec u b from rfl,Matrix.add_apply,Matrix.vecMulVec_apply,hu,one_mul]
    unfold b
    rw [Pi.sub_apply,padTag]
    by_cases eq : tag j i = tag j z
    · rw [eq, Matrix.one_apply_eq,Pi.single_eq_same]
      ring
    · rw [Matrix.one_apply_ne (Ne.symm eq),Pi.single_eq_of_ne eq,sub_zero,zero_add]
  refine ⟨h,f,fun i l => ⟨M i l,(hm i l).symm⟩,hrow,invRow h hrow,?_,?_,rowEq,?_⟩
  · intro x
    have e : h.val.row j = Pi.single j 1 := by
      funext l
      rw [Matrix.row_apply,hrow _ _ le_rfl, Matrix.one_apply,Pi.single_apply]
      simp [eq_comm]
    apply Units.ext
    change h.val * Cmat j x = Cmat j (truncate j h x) * h.val
    unfold Cmat
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_vecMulVec,
      Matrix.vecMulVec_mul, single_one_vecMul,e,padTrunc j h hrow]
  · intro x
    change h.val (tag j z) ⬝ᵥ pad j x = _
    rw [padProd]
    apply Finset.sum_congr rfl
    intro i _
    dsimp only
    rw [rowEq]
  · intro i l hl he
    have hne : l ≠ tag j z := by intro e; have hh : l.val = j.val-1 := congrArg Fin.val e; omega
    have hb' : b l = 0 := by
      simp [b,pad,Pi.single_eq_of_ne hne,show l.val < j.val by omega,he]
    rw [hm,show M = 1 + vecMulVec u b from rfl,Matrix.add_apply,Matrix.vecMulVec_apply,hb',mul_zero,add_zero]
    by_cases hi : i = l <;> simp [Matrix.one_apply,hi]
end MG

end

section
namespace MG
open scoped Classical
noncomputable section
variable {A F V : Type} [CommRing A] [Nontrivial A] [Field F] [Algebra F A]
  {n : ℕ} [AddCommGroup V] [Module ℂ V]
  {X : Type} {s : X → G A n} {r : ℕ}
  (ψ : A → ℂˣ) (π : Representation ℂ (G A n) V) (W : V →ₗ[ℂ] ℂ)
  (hw : ∀ u, N u → ∀ v, W (π u v) = (ψ (adj 1 u) : ℂ) * W v)
include hw in
theorem covW (h : G A n) (hr : Rows r h) (u : G A n) (hu : T r u) (v : V) :
    W (π h (π u v)) = (ψ (adj (r+1) u) : ℂ) * W (π h v) := by
  obtain ⟨ht,he⟩ := conj r h hr (rowsInv hr) u hu
  have he' : adj 1 (h*u*h⁻¹) = adj (r+1) (h*u*h⁻¹) := by
    unfold adj
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
    split_ifs with h1 h2
    · rfl
    · rw [ht.2 i l (by omega), Matrix.one_apply_ne (by omega)]
    · omega
    · rfl
  have hh := hw _ ht.1 (π h v)
  rw [he',he,← Module.End.mul_apply,← map_mul,inv_mul_cancel_right] at hh
  rw [← Module.End.mul_apply,← map_mul]
  exact hh
def LinW (s : X → G A n) (hf : ∀ v, (Function.support (ValW π W s v)).Finite) : V →ₗ[ℂ] ℂ where
  toFun := SumW π W s
  map_add' v w := by
    unfold SumW ValW
    simp only [map_add]
    exact finsum_add_distrib (hf v) (hf w)
  map_smul' c v := by
    unfold SumW ValW
    simp [mul_finsum]
theorem prodSum {B : Type} (f : B × X → ℂ) (hf : (Function.support f).Finite) :
    (∑ᶠ t, f t) = ∑ᶠ a, ∑ᶠ x, f (a,x) := by
  let S := hf.toFinset
  let U := S.image Prod.fst
  let T := S.image Prod.snd
  have he (a : B) (x : X) (h : f (a,x) ≠ 0) : a ∈ U ∧ x ∈ T := by
    have hm : (a,x) ∈ S := (hf.mem_toFinset).mpr h
    exact ⟨Finset.mem_image_of_mem Prod.fst hm,Finset.mem_image_of_mem Prod.snd hm⟩
  have hx (a : B) : (∑ᶠ x, f (a,x)) = ∑ x ∈ T, f (a,x) :=
    finsum_eq_sum_of_support_subset _ fun x h => (he a x h).2
  simp_rw [hx]
  rw [finsum_eq_sum_of_support_subset f (s:=U ×ˢ T) (by
    rintro ⟨a,x⟩ h
    exact Finset.mem_product.mpr (he a x h)),Finset.sum_product]
  symm
  apply finsum_eq_sum_of_support_subset
  intro a h
  by_contra hn
  exact h (Finset.sum_eq_zero fun x _ => not_ne_iff.mp fun e => hn (he a x e).1)
end
end MG
end

section
namespace MG
theorem freqInj {F A : Type} [Field F] [CommRing A] [Nontrivial A] [Algebra F A]
    (ψ : A → ℂˣ) (ha : ∀ x y, ψ (x+y) = ψ x * ψ y) (hne : ∃ x, ψ x ≠ 1)
    {m : ℕ} (a b : Fin m → F)
    (h : ∀ x : Fin m → A, ψ (∑ i, algebraMap F A (a i) * x i) =
      ψ (∑ i, algebraMap F A (b i) * x i)) : a = b := by
  classical
  let j := algebraMap F A
  funext i
  by_contra hne'
  obtain ⟨y,hy⟩ := hne
  let t := j ((a i - b i)⁻¹) * y
  have hh : ψ (j (a i)*t) = ψ (j (b i)*t) := by
    simpa [Pi.single_apply,mul_ite,j] using h (Pi.single i t)
  have eq : j (a i)*t = y + j (b i)*t := by
    rw [← sub_eq_iff_eq_add,← sub_mul,← map_sub]
    unfold t
    rw [← mul_assoc,← map_mul,mul_inv_cancel₀ (sub_ne_zero.mpr hne'),map_one,one_mul]
  rw [eq,ha] at hh
  exact hy (mul_right_cancel (hh.trans (one_mul _).symm))

theorem finiteFreq {p : ℕ} [Fact p.Prime] {F A : Type} [Field F] [CharP F p]
    [CommRing A] [Nontrivial A] [Algebra F A] [TopologicalSpace A] [T2Space A]
    [IsTopologicalRing A] (ψ : A → ℂˣ)
    (hc : ∃ C : Set A, IsCompact C ∧ ∀ x : A, ∃ a : F, x - algebraMap F A a ∈ C)
    (ha : ∀ x y, ψ (x+y) = ψ x * ψ y)
    (hj : ∀ x : A, (∀ a : F, ψ (algebraMap F A a * x) = 1) ↔ x ∈ Set.range (algebraMap F A))
    (hne : ∃ x, ψ x ≠ 1) {m : ℕ} (U : Set (Fin m → A)) (ho : IsOpen U) (hz : 0 ∈ U) :
    Set.Finite {a : Fin m → F | ∀ x ∈ U, ψ (∑ i, algebraMap F A (a i) * x i) = 1} := by
  classical
  let j := algebraMap F A
  let χ := fun (a : Fin m → F) (x : Fin m → A) => ψ (∑ i, j (a i)*x i)
  let S := {a : Fin m → F | ∀ x ∈ U, χ a x = 1}
  have h0 : ψ 0 = 1 := mul_right_cancel ((ha 0 0).symm.trans (by simp : ψ (0+0) = 1 * ψ 0))
  have hp (x : A) : (ψ x)^p = 1 := by
    have pp (n : ℕ) : (ψ x)^n = ψ (n • x) := by
      induction n with
      | zero => simp [h0]
      | succ n ih => rw [pow_succ,ih,succ_nsmul,ha]
    have ep : (p:A) = 0 := by simpa only [map_natCast,map_zero] using congrArg j (CharP.cast_eq_zero F p)
    rw [pp,nsmul_eq_mul,ep,zero_mul,h0]
  obtain ⟨C,hC,hcov⟩ := hc
  letI : CompactSpace C := isCompact_iff_compactSpace.mp hC
  let ι := fun (y : Fin m → C) (i : Fin m) => (y i).val
  have hι : Continuous ι := continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i)
  let W := fun x : Fin m → C => {y : Fin m → C | ι y - ι x ∈ U}
  have op (x : Fin m → C) : IsOpen (W x) := ho.preimage (hι.sub continuous_const)
  obtain ⟨B,hB⟩ := isCompact_univ.elim_finite_subcover W op
    (fun y _ => Set.mem_iUnion.mpr ⟨y,show ι y - ι y ∈ U by simpa using hz⟩)
  let f : S → B → rootsOfUnity p ℂ := fun a x => ⟨χ a.val (ι x.val), hp _⟩
  change S.Finite
  change Finite S
  apply Finite.of_injective f
  intro a b eq
  apply Subtype.ext
  apply freqInj ψ ha hne
  intro x
  choose d hd using fun i => hcov (x i)
  let y := fun i => (⟨x i - j (d i),hd i⟩ : C)
  obtain ⟨z,hz',h⟩ := Set.mem_iUnion₂.mp (hB (Set.mem_univ y))
  have atz (a : S) : χ a.val x = χ a.val (ι z) := by
    have e : x = ((ι y - ι z) + ι z) + (fun i => j (d i)) := by
      rw [sub_add_cancel]
      ext i
      exact (sub_add_cancel _ _).symm
    have et : ψ (∑ i, j (a.val i) * j (d i)) = 1 := by
      have hh := (hj (j (∑ i, a.val i * d i))).mpr ⟨_,rfl⟩ 1
      simpa only [map_one,one_mul,map_sum,map_mul] using hh
    have hh := a.property _ h
    unfold χ at hh ⊢
    rw [e]
    simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib,ha,et,hh,mul_one,one_mul]
  exact (atz a).trans ((congrArg Subtype.val (congrFun eq ⟨z,hz'⟩)).trans (atz b).symm)
end MG


end

section

namespace MG
open Matrix
open scoped Classical
abbrev NZ (F : Type) [Field F] (m : ℕ) := {a : Fin m → F // a ≠ 0}
variable {A F : Type} [CommRing A] [Nontrivial A] [Field F] [Algebra F A] {n : ℕ}

theorem stepSec {X : Type} {s : X → G A n} (j : Fin n) (hj : 0 < j.val)
    (hs : SectionG F (j.val-1) X s) (h : NZ F j.val → G A n)
    (hr : ∀ a, Rat F (h a)) (hrw : ∀ a, Rows j.val (h a))
    (hl : ∀ a i, (h a).val (tag j ⟨j.val-1,by omega⟩) (tag j i) = algebraMap F A (a.val i)) :
    SectionG F j.val (NZ F j.val × X) (fun t => s t.2 * h t.1) := by
  let z : Fin j.val := ⟨j.val-1,by omega⟩
  let r := tag j z
  have rv : r.val = j.val-1 := rfl
  have sr (x : X) : Rows j.val (s x) := fun i l hi => (hs.ok x).2 i l (by omega)
  have rowsV (x : X) (a : NZ F j.val) (i : Fin j.val) :
      (s x*h a).val r (tag j i) = algebraMap F A (a.val i) := by
    rw [← hl]
    change ((s x).val * (h a).val) r (tag j i) = (h a).val r (tag j i)
    simp [Matrix.mul_apply,fun l => (hs.ok x).2 r l rv.ge, Matrix.one_apply]
  refine ⟨fun t => ⟨ratMul (hs.ok _).1 (hr _), rowsMul (sr _) (hrw _)⟩,?_,?_⟩
  · intro g rg sg
    choose a ha using fun i : Fin j.val => rg r (tag j i)
    have ne : a ≠ 0 := by
      intro hn
      have ee : (g.val*(g⁻¹).val) r r = 0 := by
        rw [Matrix.mul_apply]
        apply Finset.sum_eq_zero
        intro k _
        by_cases hk : k.val < j.val
        · have eq : g.val r k = 0 := by simpa [tag,hn] using (ha ⟨k.val,hk⟩).symm
          rw [eq,zero_mul]
        rw [rowsInv sg k r (by omega),Matrix.one_apply_ne (by omega),mul_zero]
      rw [Units.mul_inv,Matrix.one_apply_eq] at ee
      exact one_ne_zero ee
    let b : NZ F j.val := ⟨a,ne⟩
    have e : ∀ k : Fin n, k.val ≤ r.val → g.val r k = (h b).val r k := by
      intro k hk
      let i : Fin j.val := ⟨k.val,by omega⟩
      exact (ha i).symm.trans (hl b i).symm
    have rj : r.val+1 = j.val := by omega
    obtain ⟨u,v,_,nu,rv',sv,eq⟩ := rowSplit (r:=r) rg (hr b)
      (rj.symm ▸ sg) (rj.symm ▸ hrw b) e
    obtain ⟨x,hx⟩ := hs.onto v rv' sv
    refine ⟨(b,x),?_⟩
    change RelG g (s x * h b)
    rw [eq,relMul]
    exact relTrans (by simpa [RelG] using nu : RelG (u*v) v) hx
  rintro ⟨a,x⟩ ⟨b,y⟩ he
  change RelG (s x*h a) (s y*h b) at he
  have aux (g k : G A n) (hk : Rows j.val k) (hg : RelG g k) (i : Fin j.val) :
      g.val r (tag j i) = k.val r (tag j i) := by
    have hh : g.val = (g*k⁻¹).val * k.val := by rw [← Units.val_mul,inv_mul_cancel_right]
    conv => rhs; rw [← Matrix.one_mul k.val]
    rw [hh,Matrix.mul_apply,Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro l _
    by_cases lt : l ≤ r
    · rw [hg r l lt]
    rw [hk l _ (by omega),Matrix.one_apply_ne (show l ≠ tag j i by
      have iv : (tag j i).val = i.val := rfl
      omega),mul_zero,mul_zero]
  have ab : a = b := by
    apply Subtype.ext
    funext i
    apply (algebraMap F A).injective
    rw [← rowsV x,← rowsV y]
    exact aux _ _ (rowsMul (sr y) (hrw b)) he i
  subst b
  exact Prod.ext rfl (hs.inj x y ((relMul _).mp he))
end MG

end

section
namespace MG
open Matrix
open scoped Classical
variable {A F : Type} [CommRing A] [Nontrivial A] [Field F] [Algebra F A] {n : ℕ}

theorem splitTop (r : ℕ) (g : G A n) (rg : Rat F g) (ng : N g) :
    ∃ a b, Rat F a ∧ Rows r a ∧ Rat F b ∧ T r b ∧ g = a*b := by
  let D : Mat A n := Matrix.of fun i j : Fin n => if j.val ≤ r then g.val i j else (1 : Mat A n) i j
  have nd (i j : Fin n) (h : j ≤ i) : D i j = (1 : Mat A n) i j := by simp [D,ng i j h]
  have hD : D.IsUpperTriangular := by
    intro i j h
    change j < i at h
    rw [nd i j (le_of_lt h),Matrix.one_apply_ne (ne_of_gt h)]
  have hd : D.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hD]
    exact Finset.prod_eq_one fun i _ => (nd i i le_rfl).trans (Matrix.one_apply_eq _)
  have un : IsUnit D := (Matrix.isUnit_iff_isUnit_det _).mpr (by rw [hd]; exact isUnit_one)
  let a := un.unit
  have eq : a.val = D := rfl
  have ra : Rat F a := by
    intro i j
    rw [eq]
    by_cases hj : j.val ≤ r
    · simpa [D,hj] using rg i j
    simpa [D,hj] using ratOne (A:=A) (F:=F) i j
  have sa : Rows r a := by
    intro i j hi
    by_cases hj : j.val ≤ r
    · exact nd i j (by omega)
    simp [eq,D,hj]
  have na : N a := nd
  refine ⟨a,a⁻¹*g,ra,sa,ratMul (ratInv ra) rg,⟨mulN (invN na) ng,?_⟩,by simp⟩
  intro i j hj
  have hle : j.val ≤ r := by omega
  change ((a⁻¹).val * g.val) i j = _
  have e : (1 : Mat A n) = (a⁻¹).val*a.val := a.inv_val.symm
  rw [e,Matrix.mul_apply,Matrix.mul_apply]
  exact Finset.sum_congr rfl fun k _ => by simp [eq,D,hle]
end MG

end

section
namespace MG
open scoped Classical
noncomputable section
variable {A F V : Type} [CommRing A] [Nontrivial A] [Field F] [Algebra F A]
  {n : ℕ} [AddCommGroup V] [Module ℂ V]
  {X : Type} {s : X → G A n} {r : ℕ}
  (ψ : A → ℂˣ) (π : Representation ℂ (G A n) V) (W : V →ₗ[ℂ] ℂ)
  (hw : ∀ u, N u → ∀ v, W (π u v) = (ψ (adj 1 u) : ℂ) * W v)
  {p : ℕ} [Fact p.Prime] [CharP F p] [TopologicalSpace A] [T2Space A] [IsTopologicalRing A]
  (hc : ∃ C : Set A, IsCompact C ∧ ∀ x : A, ∃ a : F, x - algebraMap F A a ∈ C)
  (ha : ∀ x y, ψ (x+y) = ψ x * ψ y)
  (hj : ∀ x : A, (∀ a : F, ψ (algebraMap F A a * x) = 1) ↔ x ∈ Set.range (algebraMap F A))
  (hne : ∃ x, ψ x ≠ 1)
  (hs : ∀ v : V, ∃ B : Set (Mat A n), IsOpen B ∧ 1 ∈ B ∧ ∀ u : G A n, N u → u.val ∈ B → π u v = v)
def ExpG (F : Type) [Field F] [Algebra F A] (j : Fin n) (hp : 0 < j.val)
    (e d : V → ℂ) :=
  ∃ h : NZ F j.val → G A n,
      (∀ a, Rat F (h a) ∧ Rows j.val (h a) ∧
        (∀ i : Fin j.val, (h a).val (tag j ⟨j.val-1,by omega⟩) (tag j i) = algebraMap F A (a.val i)) ∧
        (∀ (i l : Fin n), l.val+1 < j.val → (∀ hl : l.val < j.val, a.val ⟨l.val,hl⟩ = 0) →
          (h a).val i l = (1 : Mat A n) i l)) ∧
      (∀ v, (Function.support fun a => d (π (h a) v)).Finite) ∧
      (∀ v x, e (π (col j x) v) = ∑ᶠ a, (ψ (∑ i, algebraMap F A (a.val i) * x i) : ℂ) *
        d (π (h a) v))
include hw p hc ha hj hne hs in
theorem advance (j : Fin n) (hp : 0 < j.val) (hsec : SectionG F (j.val-1) X s)
    (hf : ∀ v, (Function.support (ValW π W s v)).Finite) :
    ∃ (Y : Type) (t : Y → G A n), SectionG F j.val Y t ∧
    (∀ v, (Function.support (ValW π W t v)).Finite) ∧
    ExpG ψ π F j hp (SumW π W t) (SumW π W s) := by
  choose h f hh using fun a : NZ F j.val => changeS (A:=A) j hp a.val a.property
  let t : NZ F j.val × X → G A n := fun b => s b.2 * h b.1
  let c := fun (a : NZ F j.val) (x : Fin j.val → A) =>
    (ψ (∑ i, algebraMap F A (a.val i) * x i) : ℂ)
  have eq (v : V) (x : Fin j.val → A) (a : NZ F j.val) (b : X) :
      ValW π W t (π (col j x) v) (a,b) = c a x * ValW π W t v (a,b) := by
    have ht : T (j.val-1) (col j (f a x)) := by
      refine ⟨colN _ _,fun i l hl => ?_⟩
      rw [colVal,if_neg (show l ≠ j by omega),add_zero]
    change W (π (s b * h a) (π (col j x) v)) = c a x * W (π (s b * h a) v)
    rw [← Module.End.mul_apply,← map_mul,mul_assoc,(hh a).2.2.2.1 x,
      map_mul,map_mul,Module.End.mul_apply,Module.End.mul_apply,
      covW ψ π W hw (s b) (hsec.ok b).2 _ ht,colAdj j _ _ hp,if_pos (by omega),
      (hh a).2.2.2.2.1 x,map_mul,Module.End.mul_apply]
  have ft (v : V) : (Function.support (ValW π W t v)).Finite := by
    obtain ⟨B,hB,h1,hv⟩ := hs v
    let U := {x : Fin j.val → A | (col j x).val ∈ B}
    have ho : IsOpen U := hB.preimage (colCont j)
    have hz : 0 ∈ U := by simpa [U,colZero] using h1
    have fin := finiteFreq (p:=p) ψ hc ha hj hne U ho hz
    have fin' := fin.preimage (f:=fun a : NZ F j.val => a.val) Subtype.val_injective.injOn
    apply (fin'.biUnion fun a _ => (hf (π (h a) v)).image (fun b => (a,b))).subset
    rintro ⟨a,b⟩ hab
    have hh' : ValW π W t v (a,b) ≠ 0 := hab
    apply Set.mem_iUnion₂.mpr
    refine ⟨a,?_,b,?_,rfl⟩
    · intro x hx
      have ec := eq v x a b
      rw [hv _ (colN _ _) hx] at ec
      apply Units.ext
      exact mul_right_cancel₀ hh' (ec.symm.trans (one_mul _).symm)
    · change W (π (s b) (π (h a) v)) ≠ 0
      rw [← Module.End.mul_apply,← map_mul]
      exact hh'
  refine ⟨_,t,stepSec j hp hsec h (fun a => (hh a).1) (fun a => (hh a).2.1)
    (fun a => (hh a).2.2.2.2.2.1),ft,h,fun a => ⟨(hh a).1,(hh a).2.1,(hh a).2.2.2.2.2⟩,?_,?_⟩
  · intro v
    apply ((ft v).image Prod.fst).subset
    intro a ha'
    by_contra hnot
    apply ha'
    apply finsum_eq_zero_of_forall_eq_zero
    intro b
    by_contra he
    apply hnot
    refine ⟨(a,b),?_,rfl⟩
    change W (π (s b * h a) v) ≠ 0
    rw [map_mul,Module.End.mul_apply]
    exact he
  · intro v x
    unfold SumW
    rw [prodSum _ (ft _)]
    apply finsum_congr
    intro a
    rw [mul_finsum]
    apply finsum_congr
    intro b
    rw [eq]
    simp only [ValW,t,map_mul,Module.End.mul_apply,c]
end
end MG
end

section
namespace MG
open scoped Classical
noncomputable section
variable {A F V : Type} [CommRing A] [Nontrivial A] [Field F] [Algebra F A]
  {n : ℕ} [AddCommGroup V] [Module ℂ V]
  {X : Type} {s : X → G A n} {r : ℕ}
  (ψ : A → ℂˣ) (π : Representation ℂ (G A n) V) (W : V →ₗ[ℂ] ℂ)
  (hw : ∀ u, N u → ∀ v, W (π u v) = (ψ (adj 1 u) : ℂ) * W v)
  {p : ℕ} [Fact p.Prime] [CharP F p] [TopologicalSpace A] [T2Space A] [IsTopologicalRing A]
  (hc : ∃ C : Set A, IsCompact C ∧ ∀ x : A, ∃ a : F, x - algebraMap F A a ∈ C)
  (ha : ∀ x y, ψ (x+y) = ψ x * ψ y)
  (hj : ∀ x : A, (∀ a : F, ψ (algebraMap F A a * x) = 1) ↔ x ∈ Set.range (algebraMap F A))
  (hne : ∃ x, ψ x ≠ 1)
  (hs : ∀ v : V, ∃ B : Set (Mat A n), IsOpen B ∧ 1 ∈ B ∧ ∀ u : G A n, N u → u.val ∈ B → π u v = v)

def Realizes (F : Type) [Field F] [Algebra F A] (r : ℕ) (e : V →ₗ[ℂ] ℂ) :=
  ∃ (X : Type) (s : X → G A n), SectionG F r X s ∧
    (∀ v, (Function.support (ValW π W s v)).Finite) ∧ ∀ v, e v = SumW π W s v
theorem firstSec : SectionG F 0 Unit (fun _ => (1 : G A n)) := by
  refine ⟨fun _ => ⟨ratOne,rowsOne⟩,?_,fun x y _ => Subsingleton.elim x y⟩
  intro g _ hg
  have eq : g = 1 := Units.ext (Matrix.ext fun i l => hg i l (Nat.zero_le _))
  exact ⟨(),by rw [eq];exact relRefl _⟩
theorem realZero : Realizes π W F 0 W := by
  refine ⟨Unit,fun _ => 1,firstSec,fun v => Set.toFinite _,?_⟩
  intro v
  simp [SumW,ValW,finsum_eq_sum_of_fintype]
include hw p hc ha hj hne hs in
theorem realAll (r : ℕ) (hr : r < n) : ∃ e, Realizes π W F r e := by
  induction r with
  | zero => exact ⟨W,realZero π W⟩
  | succ r ih =>
    obtain ⟨_,X,s,sc,fin,_⟩ := ih (by omega)
    obtain ⟨Y,t,ht,ft,_⟩ := advance (p:=p) ψ π W hw hc ha hj hne hs ⟨r+1,hr⟩
        (by simp) sc fin
    exact ⟨LinW π W t ft,Y,t,ht,ft,fun _ => rfl⟩
include hw hj in
theorem realP {e : V →ₗ[ℂ] ℂ} (he : Realizes π W F r e) (g : G A n)
    (rg : Rat F g) (sg : Rows r g) (v : V) : e (π g v) = e v := by
  obtain ⟨X,t,ht,ft,eq⟩ := he
  rw [eq,eq,← sumSame ψ π W hj hw (rightSec ht rg sg) ht v]
  exact finsum_congr fun x => by simp only [ValW,map_mul,Module.End.mul_apply]
include hw hj in
theorem realN {e : V →ₗ[ℂ] ℂ} (he : Realizes π W F r e) (g : G A n)
    (rg : Rat F g) (ng : N g) (v : V) : e (π g v) = e v := by
  obtain ⟨a,b,ra,sa,rb,tb,rfl⟩ := splitTop r g rg ng
  rw [map_mul,Module.End.mul_apply,realP ψ π W hw hj he a ra sa]
  obtain ⟨X,t,ht,ft,eq⟩ := he
  rw [eq,eq]
  apply finsum_congr
  intro x
  unfold ValW
  rw [← Module.End.mul_apply,← map_mul]
  exact sameW ψ π W hj hw (ratMul (ht.ok x).1 rb) (ht.ok x).1
    (conj r (t x) (ht.ok x).2 (rowsInv (ht.ok x).2) b tb).1.1 v
include hw p hc ha hj hne hs in
theorem realStep (j : Fin n) (hp : 0 < j.val) {e d : V →ₗ[ℂ] ℂ}
    (h₁ : Realizes π W F j.val e) (h₀ : Realizes π W F (j.val-1) d) :
    ExpG ψ π F j hp e d := by
  obtain ⟨X,s,sc,fin,eq⟩ := h₀
  obtain ⟨Y,t,ht,ft,h⟩ := advance (p:=p) ψ π W hw hc ha hj hne hs j hp sc fin
  obtain ⟨Z,u,hu,fu,eq'⟩ := h₁
  have eu : (e : V → ℂ) = SumW π W t :=
    funext fun v => (eq' v).trans (sumSame ψ π W hj hw hu ht v)
  rw [eu,show (d : V → ℂ) = SumW π W s from funext eq]
  exact h
end
end MG
end

section
namespace MG
open Matrix
open scoped Classical
variable {A : Type} [CommRing A] {n : ℕ}

def Reps (F : Type) [Field F] [Algebra F A] (S : Set (G A n)) :=
  let P := fun g : G A n => Rat F g ∧ ∀ i j : Fin n,
    i.val + 1 = n → g.val i j = (1 : Mat A n) i j
  (∀ g ∈ S, P g) ∧ ∀ g, P g → ∃! u, u ∈ S ∧ N (g*u⁻¹)

variable [Nontrivial A] {F : Type} [Field F] [Algebra F A] {X : Type} {s : X → G A n}

theorem lastRows {g : G A n} :
    Rows (n-1) g ↔ ∀ i j : Fin n, i.val + 1 = n → g.val i j = (1 : Mat A n) i j :=
  ⟨fun h i j hi => h i j (by omega),fun h i j hi => h i j (by omega)⟩

theorem repsRange (hs : SectionG F (n-1) X s) : Reps F (Set.range s) := by
  constructor
  · rintro _ ⟨x,rfl⟩
    exact ⟨(hs.ok x).1,lastRows.mp (hs.ok x).2⟩
  intro g hg
  obtain ⟨x,hx⟩ := hs.onto g hg.1 (lastRows.mpr hg.2)
  refine ⟨s x,⟨⟨x,rfl⟩,hx⟩,?_⟩
  rintro _ ⟨⟨y,rfl⟩,hy⟩
  exact congrArg s (hs.inj _ _ (relTrans (relSym hy) hx))

theorem repsSection {S : Set (G A n)} (hr : Reps F S) :
    SectionG F (n-1) S Subtype.val := by
  refine ⟨fun x => ⟨(hr.1 _ x.property).1,lastRows.mpr (hr.1 _ x.property).2⟩,?_,?_⟩
  · intro g rg sg
    obtain ⟨u,⟨hu,nu⟩,_⟩ := hr.2 g ⟨rg,lastRows.mp sg⟩
    exact ⟨⟨u,hu⟩,nu⟩
  intro x y h
  apply Subtype.ext
  exact (hr.2 x.val (hr.1 _ x.property)).unique ⟨x.property,relRefl _⟩ ⟨y.property,h⟩

variable {V : Type} [AddCommGroup V] [Module ℂ V]
theorem repsValue (ψ : A → ℂˣ) (π : Representation ℂ (G A n) V) (W : V →ₗ[ℂ] ℂ)
    (hj : ∀ x : A, (∀ a : F, ψ (algebraMap F A a * x) = 1) ↔ x ∈ Set.range (algebraMap F A))
    (hw : ∀ u, N u → ∀ v, W (π u v) = (ψ (adj 1 u) : ℂ) * W v)
    (hs : SectionG F (n-1) X s) {S : Set (G A n)} (hr : Reps F S) (v : V)
    (fin : Set.Finite {x : X | ValW π W s v x ≠ 0}) :
    Set.Finite {x : S | W (π x.val v) ≠ 0} ∧ SumW π W s v = ∑ᶠ x : S, W (π x.val v) := by
  have ht := repsSection hr
  refine ⟨?_,sumSame ψ π W hj hw hs ht v⟩
  obtain ⟨e,he⟩ := equivSec hs ht
  apply (fin.image e).subset
  intro y hy
  obtain ⟨x,rfl⟩ := e.surjective y
  refine ⟨x,?_,rfl⟩
  change W (π (s x) v) ≠ 0
  rw [sameW ψ π W hj hw (hs.ok x).1 (ht.ok (e x)).1 (he x) v]
  exact hy
end MG

end

section

open Matrix
namespace MG
variable {A : Type} [CommRing A] {n : ℕ}

def plus {X : Type} [Add X] (ν : (X → ℂ) →ₗ[ℂ] ℂ) :=
  ν (fun _ => 1) = 1 ∧ ∀ a f, ν (fun x => f (x+a)) = ν f

def shift {X Y : Type} (μ : (X → ℂ) →ₗ[ℂ] ℂ) (u : X → Y) : (Y → ℂ) →ₗ[ℂ] ℂ :=
  { toFun := fun f => μ (fun x => f (u x))
    map_add' := fun f g => map_add μ (f ∘ u) (g ∘ u)
    map_smul' := fun c f => map_smul μ c (f ∘ u) }

def pair {X Y Z : Type} (ν : (Y → ℂ) →ₗ[ℂ] ℂ) (μ : (X → ℂ) →ₗ[ℂ] ℂ)
    (u : X → Y → Z) : (Z → ℂ) →ₗ[ℂ] ℂ :=
  { toFun := fun f => ν (fun y => μ (fun x => f (u x y)))
    map_add' := by
      intro f g
      change ν _ = ν _ + ν _
      rw [← map_add]; congr 1; funext y
      exact map_add μ (fun x => f (u x y)) (fun x => g (u x y))
    map_smul' := by
      intro c f
      change ν _ = c • ν _
      rw [← map_smul]; congr 1; funext y
      exact map_smul μ c (fun x => f (u x y)) }

theorem constM {X : Type} {μ : (X → ℂ) →ₗ[ℂ] ℂ} (h : μ (fun _ => 1) = 1) (c : ℂ) :
    μ (fun _ => c) = c := by
  simpa [h,Pi.smul_def] using map_smul μ c (fun _ => (1 : ℂ))

theorem smulM {X : Type} (μ : (X → ℂ) →ₗ[ℂ] ℂ) (c : ℂ) (f : X → ℂ) :
    μ (fun x => c * f x) = c * μ f := map_smul μ c f

theorem agree {H : Type} [Group H] {S : H → Prop} {μ : (H → ℂ) →ₗ[ℂ] ℂ}
    (h : avg S μ) {f g : H → ℂ} (he : ∀ x, S x → f x = g x) : μ f = μ g := by
  apply sub_eq_zero.mp
  rw [← map_sub]
  exact h.2.1 _ (fun x hx => sub_eq_zero.mpr (he x hx))

theorem exch {X Y : Type} (μ : (X → ℂ) →ₗ[ℂ] ℂ) (ν : (Y → ℂ) →ₗ[ℂ] ℂ)
    (H : Y → X → ℂ) (hh : (Set.range H).Finite) :
    μ (fun x => ν (fun y => H y x)) = ν (fun y => μ (H y)) := by
  classical
  let S := hh.toFinset
  let W := fun t y => if H y = t then (1 : ℂ) else 0
  have rep' (x : X) : (fun y => H y x) = ∑ t ∈ S, t x • W t := by
    funext y
    simp [Finset.sum_apply,W,S]
  have rep'' : (fun y => μ (H y)) = ∑ t ∈ S, μ t • W t := by
    funext y
    simp [Finset.sum_apply,W,S]
  rw [rep'',map_sum]
  have ee : (fun x => ν (fun y => H y x)) = ∑ t ∈ S, ν (W t) • t := by
    funext x
    rw [rep',map_sum,Finset.sum_apply]
    simp [mul_comm]
  rw [ee,map_sum]
  simp [mul_comm]

theorem finRan {F : Type} [Field F] [Algebra F A] [TopologicalSpace A] [IsTopologicalRing A]
    {Y : Type} (hc : ∃ C : Set A, IsCompact C ∧ ∀ x : A, ∃ a : F, x - algebraMap F A a ∈ C)
    (H : A → Y) (hr : ∀ x a, H (x+algebraMap F A a) = H x)
    (hs : ∃ B : Set A, IsOpen B ∧ 0 ∈ B ∧ ∀ x, ∀ a ∈ B, H (x+a) = H x) :
    (Set.range H).Finite := by
  obtain ⟨B,hB,h0,h⟩ := hs
  obtain ⟨C,hC,hr'⟩ := hc
  haveI := isCompact_iff_compactSpace.mp hC
  have hl : IsLocallyConstant H := by
    intro S
    apply isOpen_iff_forall_mem_open.mpr
    intro x hx
    refine ⟨(fun y => y-x) ⁻¹' B, fun y hy => ?_, hB.preimage (by fun_prop), by simpa⟩
    have he := h x (y-x) hy
    rw [add_sub_cancel] at he
    exact (show H y ∈ S by rw [he]; exact hx)
  refine (show  IsLocallyConstant (fun c : C => H c.val) from fun S => (hl S).preimage continuous_subtype_val).range_finite.subset ?_
  rintro _ ⟨x,rfl⟩
  obtain ⟨a,ha⟩ := hr' x
  exact ⟨⟨_,ha⟩, by simpa using (hr (x-algebraMap F A a) a).symm⟩
end MG
end

section

namespace MG

theorem mean (p : ℕ) [Fact p.Prime] (A : Type) [CommRing A] [CharP A p] (r : ℕ) :
    ∃ μ : ((Fin r → A) → ℂ) →ₗ[ℂ] ℂ, μ (fun _ => 1) = 1 ∧
      ∀ a f, μ (fun x => f (x+a)) = μ f := by
  classical
  letI : Algebra (ZMod p) A := ZMod.algebra _ _
  let X := Fin r → A
  let d := fun (t : X × (X → ℂ)) (x : X) => t.2 (x+t.1) - t.2 x
  let W := Submodule.span ℂ (Set.range d)
  have hn : (fun _ : X => (1 : ℂ)) ∉ W := by
    intro h
    obtain ⟨c,hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp h
    let Y := Submodule.span (ZMod p) (Prod.fst '' (c.support : Set (X × (X → ℂ))))
    haveI : Module.Finite (ZMod p) Y :=
      Module.Finite.span_of_finite _ (c.support.finite_toSet.image _)
    haveI : Finite Y := Module.finite_of_finite (ZMod p)
    letI := Fintype.ofFinite Y
    have hsum : (∑ x : Y, (1 : ℂ)) = 0 := by
      calc
        _ = ∑ x : Y, ∑ t ∈ c.support, c t * d t x.val := by
          apply Finset.sum_congr rfl
          intro x _
          simpa only [Finsupp.sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
            (congrFun hc x.val).symm
        _ = 0 := by
          rw [Finset.sum_comm]
          apply Finset.sum_eq_zero
          intro t ht
          let a : Y := ⟨t.1, Submodule.subset_span ⟨t,ht,rfl⟩⟩
          simp only [← Finset.mul_sum, d, Finset.sum_sub_distrib]
          exact mul_eq_zero_of_right _ (sub_eq_zero.mpr <|
            Equiv.sum_comp (Equiv.addRight a) (fun x : Y => t.2 x.val))
    simpa using hsum
  obtain ⟨μ,hμ,h1⟩ := LinearMap.exists_extend_of_notMem (0 : W →ₗ[ℂ] ℂ) hn 1
  refine ⟨μ,h1,?_⟩
  intro a f
  apply sub_eq_zero.mp
  rw [← map_sub]
  exact DFunLike.congr_fun hμ (⟨d (a,f),Submodule.subset_span ⟨(a,f),rfl⟩⟩ : W)

end MG
end

section

open Matrix
namespace MG
variable {A : Type} [CommRing A] {n : ℕ}

theorem same {r s : ℕ} {x y : G A n} (hx : N x) (hy : N y)
    (hs : ∀ i j : Fin n, j.val < r ∨ (j.val = r ∧ s ≤ i.val) → x.val i j = y.val i j) :
    Layer r s (x*y⁻¹) := by
  refine ⟨mulN hx (invN hy),?_⟩
  intro i j h
  change (x.val * (y⁻¹).val) i j = _
  have he : y.val * (y⁻¹).val = 1 := y.val_inv
  rw [← he, Matrix.mul_apply, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro k _
  rcases le_or_gt k j with e|e
  · rw [hs i k (by omega)]
  · rw [invN hy k j e.le, Matrix.one_apply_ne (ne_of_gt e),mul_zero,mul_zero]

theorem comm (j : Fin n) (i : Fin j.val) (a : A) (x : G A n) (hx : N x) :
    Layer j.val i.val ((root j i a * x) * (x * root j i a)⁻¹) := by
  have h : N (root j i a) := colN _ _
  apply same (mulN h hx) (mulN hx h)
  intro u v hv
  rw [Units.val_mul,Units.val_mul,rootVal,add_mul,mul_add,one_mul,mul_one,Matrix.add_apply,Matrix.add_apply]
  congr 1
  have ti : (tag j i).val = i.val := rfl
  by_cases hvj : v = j
  · subst v
    rw [Matrix.mul_single_apply_same,hx u (tag j i) (by omega)]
    by_cases hu : u = tag j i
    · subst u
      rw [Matrix.single_mul_apply_same,hx j j le_rfl,Matrix.one_apply_eq,Matrix.one_apply_eq,
        one_mul,mul_one]
    · rw [Matrix.single_mul_apply_of_ne _ _ _ _ _ hu,Matrix.one_apply_ne hu,zero_mul]
  · rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ hvj]
    by_cases hu : u = tag j i
    · subst u
      rw [Matrix.single_mul_apply_same,hx j v (by omega),Matrix.one_apply_ne (Ne.symm hvj),mul_zero]
    · rw [Matrix.single_mul_apply_of_ne _ _ _ _ _ hu]

theorem peel (j : Fin n) (i : Fin j.val) (x : G A n) (hx : Layer j.val (i.val+1) x) :
    ∃ a, Layer j.val i.val (x * (root j i a)⁻¹) := by
  refine ⟨x.val (tag j i) j,same hx.1 (colN _ _) ?_⟩
  intro u v hv
  change x.val u v = (root j i (x.val (tag j i) j)).val u v
  rw [rootVal,Matrix.add_apply]
  have ti : (tag j i).val = i.val := rfl
  by_cases ht : tag j i = u ∧ j = v
  · obtain ⟨rfl,rfl⟩ := ht
    rw [Matrix.single_apply_same,Matrix.one_apply_ne (show tag j i ≠ j by omega),zero_add]
  · rw [Matrix.single_apply_of_ne _ _ _ _ _ ht,add_zero]
    exact hx.2 u v (by omega)

theorem merge (j : Fin n) (hj : 0 < j.val) (z : G A n) (hz : T (j.val-1) z) :
    ∃ a : Fin j.val → A, ∀ b, T j.val ((col j b*z) * (col j (b+a))⁻¹) := by
  let a := fun i : Fin j.val => z.val (tag j i) j
  refine ⟨a,fun b => same (mulN (colN _ _) hz.1) (colN _ _) ?_⟩
  intro u v hv
  change (Cmat j b * z.val) u v = _
  rw [colVal,Cmat,add_mul,one_mul,vecMulVec_mul,single_vecMul,one_smul,Matrix.add_apply,vecMulVec_apply]
  change z.val u v + pad j b u * z.val j v = _
  rw [hz.1 j v (by omega)]
  by_cases e : v = j
  · subst v
    rw [if_pos rfl,Matrix.one_apply_eq,mul_one]
    by_cases h : u.val < j.val
    · rw [Matrix.one_apply_ne (show u ≠ j by omega),zero_add]
      simp [pad,h,a,tag,add_comm]
    · rw [hz.1 u j (by omega)]
      simp [pad,h]
  · rw [if_neg e,Matrix.one_apply_ne (Ne.symm e),mul_zero,hz.2 u v (by omega)]

end MG
end

section

namespace MG

variable {A : Type} [CommRing A] {n : ℕ} [TopologicalSpace A] [IsTopologicalRing A]

def Good (F : Type) [Field F] [Algebra F A] (f : G A n → ℂ) :=
  (∀ (j : Fin n) (i : Fin j.val) (a : F) (x : G A n), N x →
    f (root j i (algebraMap F A a) * x) = f x) ∧
  (∀ (j : Fin n) (i : Fin j.val), ∃ B : Set A, IsOpen B ∧ 0 ∈ B ∧
    ∀ x : G A n, N x → ∀ a ∈ B, f (x * root j i a) = f x)

end MG
end

section

namespace MG

variable {A : Type} [CommRing A] {n : ℕ}

theorem rootAdd (j : Fin n) (i : Fin j.val) (a b : A) :
    root j i (a+b) = root j i a * root j i b := by
  unfold root
  rw [← colAdd,Pi.single_add]

theorem topLayer (g : G A n) (l : ℕ) (hl : n ≤ l+1) (hg : T l g) : g = 1 := by
  apply Units.ext
  ext i j
  exact hg.2 i j (by omega)

theorem endLayer {j : Fin n} (hj : 0 < j.val) (x : G A n) (hx : T (j.val-1) x) :
    Layer j.val j.val x := by
  refine ⟨hx.1,?_⟩
  intro i h hi
  rcases hi with hi|hi
  · exact hx.2 i h (by omega)
  · exact hx.1 i h (by omega)

theorem rootT (j : Fin n) (i : Fin j.val) (a : A) (l : ℕ) (hl : l < j.val) :
    T l (root j i a) := by
  refine ⟨colN _ _,?_⟩
  intro k h hk
  simp [root,colVal,show h ≠ j by omega]

variable {F : Type} [Field F] [Algebra F A] [TopologicalSpace A] [IsTopologicalRing A]

def Prepared (F : Type) [Field F] [Algebra F A] (l : ℕ) (f : G A n → ℂ) (r s : ℕ) :=
  ∃ g : G A n → ℂ, Good F g ∧ (∀ z, Layer r s z → ∀ x, N x → g (z*x) = g x) ∧
    ∀ μ, avg (T l) μ → μ f = μ g

theorem progress (hc : ∃ C : Set A, IsCompact C ∧ ∀ x : A, ∃ a : F, x - algebraMap F A a ∈ C)
    {ν : (A → ℂ) →ₗ[ℂ] ℂ} (hν : plus ν)
    {l : ℕ} {f : G A n → ℂ} (j : Fin n) (hj : l < j.val) (i : Fin j.val)
    (hg : Prepared F l f j.val i.val) : Prepared F l f j.val (i.val+1) := by
  classical
  obtain ⟨g,hg,hi,hm⟩ := hg
  let u := root (A := A) j i
  have hu (a : A) : N (u a) := colN _ _
  have hu' (a b : A) : u (a+b) = u a * u b := rootAdd j i a b
  have eq (a : A) (x : G A n) (hx : N x) : g (u a*x) = g (x*u a) := by
    simpa only [u,inv_mul_cancel_right] using hi _ (comm j i a x hx) _ (mulN hx (hu a))

  let v := fun x => ν (fun a => g (u a*x))
  have vr (x : G A n) (hx : N x) : v x = ν (fun a => g (x*u a)) :=
    congrArg ν (funext fun a => eq a x hx)
  have vl (z : G A n) (hz : N z) (he : ∀ x, N x → g (z*x) = g x) (x : G A n) (hx : N x) :
      v (z*x) = v x := by
    rw [vr _ (mulN hz hx),vr _ hx]
    congr 1; funext a
    rw [mul_assoc,he _ (mulN hx (hu a))]
  refine ⟨v,⟨?_,?_⟩,?_,?_⟩
  · intro k t a
    exact vl _ (colN _ _) (hg.1 k t a)
  · intro k t
    obtain ⟨B,hB,h0,h⟩ := hg.2 k t
    refine ⟨B,hB,h0,?_⟩
    intro x hx a ha
    unfold v
    congr 1; funext b
    rw [← mul_assoc,h _ (mulN (hu b) hx) _ ha]
  · intro z hz x hx
    obtain ⟨a,ha⟩ := peel j i z hz
    have hv := vl _ ha.1 (hi _ ha) _ (mulN (hu a) hx)
    change v (z*(u a)⁻¹*(u a*x)) = v (u a*x) at hv
    rw [← mul_assoc,inv_mul_cancel_right] at hv
    rw [hv]
    simpa only [hu',mul_assoc] using hν.2 a (fun b => g (u b*x))
  · intro μ hμ
    rw [hm _ hμ]
    let H := fun (a : A) (x : G A n) => if N x then g (x*u a) else 0
    have hf : (Set.range H).Finite := by
      apply finRan hc H
      · intro a b
        funext x
        by_cases hx : N x
        · simp only [H,if_pos hx,add_comm a (algebraMap F A b)]
          rw [← eq _ x hx, hu', mul_assoc, hg.1 j i b _ (mulN (hu a) hx),eq _ _ hx]
        · simp [H,hx]
      · obtain ⟨B,hB,h0,h⟩ := hg.2 j i
        refine ⟨B,hB,h0,?_⟩
        intro a b hb
        funext x
        by_cases hx : N x
        · simp only [H,if_pos hx,hu',← mul_assoc]
          exact h _ (mulN hx (hu a)) _ hb
        · simp [H,hx]

    have hz (a : A) : μ (H a) = μ g := by
      rw [← hμ.2.2 _ (rootT j i a l hj) g]
      exact agree hμ (fun x hx => if_pos hx.1)
    symm
    calc
      _ = μ (fun x => ν (fun y => H y x)) := by
        apply agree hμ
        intro x hx
        simp only [vr x hx.1,H,if_pos hx.1]
      _ = ν (fun y => μ (H y)) := exch μ ν H hf
      _ = _ := by simp only [hz, constM hν.1]

theorem unique {p : ℕ} [Fact p.Prime] [CharP A p]
    (hc : ∃ C : Set A, IsCompact C ∧ ∀ x : A, ∃ a : F, x - algebraMap F A a ∈ C)
    {l : ℕ} {f : G A n → ℂ} (hf : Good F f) {μ τ' : (G A n → ℂ) →ₗ[ℂ] ℂ}
    (hμ : avg (T l) μ) (hτ : avg (T l) τ') : μ f = τ' f := by
  obtain ⟨ν,h₁,h₂⟩ := mean p A 1
  have hp : plus (shift ν (fun a => a 0)) :=
    ⟨h₁, fun a g => h₂ (fun _ => a) (fun b => g (b 0))⟩
  have pp (r : ℕ) (hr : l ≤ r) : Prepared F l f r 0 := by
    induction d : n-r generalizing r with
    | zero => exact ⟨f,hf,fun z hz x _ => by rw [topLayer z r (by omega) hz, one_mul],fun _ _ => rfl⟩
    | succ t ih =>
      by_cases h : n ≤ r+1
      · exact ⟨f,hf,fun z hz x _ => by rw [topLayer z r (by omega) hz, one_mul],fun _ _ => rfl⟩
      let j : Fin n := ⟨r+1,by omega⟩
      have hj : j.val = r+1 := rfl
      have pp' (s : ℕ) (hs : s ≤ j.val) : Prepared F l f j.val s := by
        induction s with
        | zero => exact ih (r+1) (by omega) (by omega)
        | succ s ih' => exact progress hc hp j (by omega) ⟨s,hs⟩ (ih' (by omega))
      obtain ⟨g,hg,hi,hm⟩ := pp' _ le_rfl
      exact ⟨g,hg,fun z hz => hi z (endLayer (by omega) z hz),hm⟩
  obtain ⟨g,hg,hi,hm⟩ := pp l le_rfl
  have he (ρ : (G A n → ℂ) →ₗ[ℂ] ℂ) (hρ : avg (T l) ρ) : ρ f = g 1 := by
    rw [hm ρ hρ,← constM hρ.1 (g 1)]
    exact agree hρ fun x hx => by simpa using hi _ hx _ oneN
  rw [he _ hμ,he _ hτ]
end MG
end

section

namespace MG

variable {A : Type} [CommRing A] {n : ℕ}

private theorem joinT {r : ℕ} {x y : G A n} (hx : T r x) (hy : T r y) :
    T r (x*y) := by
  refine ⟨mulN hx.1 hy.1,?_⟩
  intro i j hj
  rw [Units.val_mul,Matrix.mul_apply]
  simp only [fun k => hy.2 k j (by omega), Matrix.one_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  exact hx.2 i j hj

theorem addAvg (j : Fin n) (hj : 0 < j.val) {μ : (G A n → ℂ) →ₗ[ℂ] ℂ}
    (hμ : avg (T j.val) μ) {ν : ((Fin j.val → A) → ℂ) →ₗ[ℂ] ℂ}
    (hν : plus ν) : avg (T (j.val-1)) (pair ν μ (fun y x => y * col j x)) := by
  refine ⟨?_,?_,?_⟩
  · change ν (fun _ => μ (fun _ => 1)) = 1
    simp only [hμ.1,hν.1]
  · intro f hf
    change ν (fun x => μ (fun y => f (y * col j x))) = 0
    have hz (x : Fin j.val → A) : μ (fun y => f (y * col j x)) = 0 := by
      apply hμ.2.1
      intro y hy
      apply hf
      refine joinT ⟨hy.1,fun i k h => hy.2 i k (by omega)⟩ ⟨colN _ _,?_⟩
      intro i k h
      rw [colVal,if_neg (show k ≠ j by omega),add_zero]
    simp only [hz]
    exact map_zero ν
  · intro z hz f
    obtain ⟨a,ha⟩ := merge j hj z hz
    change ν (fun b => μ (fun y => f (y * col j b * z))) =
      ν (fun b => μ (fun y => f (y * col j b)))
    refine Eq.trans ?_ (hν.2 a (fun b => μ (fun y => f (y * col j b))))
    congr 1
    funext b
    simpa only [mul_assoc,inv_mul_cancel,mul_one] using
      hμ.2.2 _ (ha b) (fun y => f (y * col j (b+a)))

theorem rad (r : ℕ) {u : G A n} (h : R r u) : N u ∧ adj (r+1) u = 0 := by
  constructor
  · exact fun i k hik => h i k (by omega)
  · unfold adj
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro k _
    split
    · rw [h i k (by omega), Matrix.one_apply_ne (by omega)]
    · rfl

theorem vanishAvg (r : ℕ) {μ ν : (G A n → ℂ) →ₗ[ℂ] ℂ} (hμ : avg (T (r-1)) μ)
    (hν : avg (R r) ν) : avg (T (r-1)) (pair μ ν (fun u t => u*t)) := by
  refine ⟨?_,?_,?_⟩
  · change μ (fun _ => ν (fun _ => 1)) = 1
    simp only [hν.1,hμ.1]
  · intro f hf
    apply hμ.2.1
    intro t ht
    apply hν.2.1
    intro u hu
    apply hf
    exact joinT ⟨(rad r hu).1,fun i k hk => hu i k (by omega)⟩ ht
  · intro z hz f
    change μ (fun t => ν (fun u => f (u * t * z))) =
      μ (fun t => ν (fun u => f (u * t)))
    simpa only [mul_assoc] using hμ.2.2 z hz (fun t => ν (fun u => f (u * t)))

end MG
end

section

namespace MG

variable {A F V : Type} [CommRing A] [AddCommGroup V] [Module ℂ V] {n : ℕ}
variable (ψ : A → ℂˣ) (π : Representation ℂ (G A n) V) (e : V →ₗ[ℂ] ℂ)

noncomputable def wt (k : ℕ) (v : V) (x : G A n) :=
  ((ψ (adj k x))⁻¹ : ℂˣ).val * e (π x v)

noncomputable def P (k : ℕ) (μ : (G A n → ℂ) →ₗ[ℂ] ℂ) : V →ₗ[ℂ] ℂ :=
  { toFun := fun v => μ (wt ψ π e k v)
    map_add' := by
      intro x y
      change μ _ = μ _ + μ _
      rw [← map_add]
      congr 1; funext g
      simp [wt,mul_add]
    map_smul' := by
      intro c v
      change μ _ = c • μ _
      rw [← map_smul]
      congr 1; funext g
      simp [wt,mul_left_comm] }

theorem beta (ha : ∀ x y, ψ (x+y) = ψ x * ψ y) : ψ 0 = 1 := by
  have h := ha 0 0
  simp only [zero_add] at h
  exact (mul_left_cancel (show ψ 0 * ψ 0 = ψ 0 * 1 by rw [← h,mul_one]))

theorem extP {k : ℕ} {μ ρ : (G A n → ℂ) →ₗ[ℂ] ℂ} (v : V)
    (h : μ (wt ψ π e k v) = ρ (wt ψ π e k v)) :
    P ψ π e k μ v = P ψ π e k ρ v := h

theorem shiftT {k : ℕ} {μ : (G A n → ℂ) →ₗ[ℂ] ℂ}
    (hμ : avg (T k) μ) (h : G A n) (hh : Rows k h) (hi : Rows k h⁻¹) :
    avg (T k) (shift μ (fun x => h*x*h⁻¹)) := by
  refine ⟨hμ.1,fun f hf => hμ.2.1 _ (fun x hx => hf _ (conj k h hh hi x hx).1),?_⟩
  intro u hu f
  have hu' := (conj k h⁻¹ hi (by simpa using hh) u hu).1
  simpa only [shift,LinearMap.coe_mk,AddHom.coe_mk,inv_inv,mul_assoc,mul_inv_cancel,
    inv_mul_cancel,mul_one,one_mul] using hμ.2.2 _ hu' (fun x => f (h*x*h⁻¹))

theorem covP [Field F] [Algebra F A] {k : ℕ}
    (he : ∀ h, Rat F h → ∀ v, e (π h v) = e v)
    {μ : (G A n → ℂ) →ₗ[ℂ] ℂ} (hμ : avg (T k) μ)
    (hu : ∀ ρ, avg (T k) ρ → ∀ v, P ψ π e (k+1) μ v = P ψ π e (k+1) ρ v)
    (h : G A n) (hr : Rat F h) (hh : Rows k h) (hi : Rows k h⁻¹) (v : V) :
    P ψ π e (k+1) μ (π h v) = P ψ π e (k+1) μ v := by
  rw [hu _ (shiftT hμ h hh hi)]
  change μ (fun x => wt ψ π e (k+1) (π h v) (h*x*h⁻¹)) = μ _
  apply agree hμ
  intro x hx
  simp only [wt,(conj k h hh hi x hx).2, ← Module.End.mul_apply,← map_mul,
    inv_mul_cancel_right]
  rw [map_mul,Module.End.mul_apply,he h hr]

theorem sameAdj (j : Fin n) (k : ℕ) (hk : j.val ≤ k) (hk' : k ≤ j.val+1)
    {y : G A n} (hy : T j.val y) : adj k y = adj (j.val+1) y := by
  unfold adj
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro t _
  split_ifs <;> try rfl
  · rw [hy.2 i t (by omega), Matrix.one_apply_ne (by omega)]
  · omega

theorem colP (ha : ∀ x y, ψ (x+y) = ψ x * ψ y)
    (j : Fin n) (hj : 0 < j.val) (k : ℕ) (hk : j.val ≤ k) (hk' : k ≤ j.val+1)
    {μ : (G A n → ℂ) →ₗ[ℂ] ℂ} (hμ : avg (T j.val) μ)
    (ν : ((Fin j.val → A) → ℂ) →ₗ[ℂ] ℂ) (v : V) :
    P ψ π e k (pair ν μ (fun y x => y * col j x)) v =
    ν (fun x => ((ψ (if k ≤ j.val then x ⟨j.val-1,by omega⟩ else 0))⁻¹ : ℂˣ).val *
      P ψ π e (j.val+1) μ (π (col j x) v)) := by
  change ν (fun x => μ (fun y => wt ψ π e k v (y*col j x))) = _
  congr 1; funext x
  change μ _ = _ * μ (wt _ _ _ _ _)
  rw [← smulM]
  apply agree hμ
  intro y hy
  simp only [wt,mulAdj k hy.1 (colN j x),sameAdj j k hk hk' hy,colAdj j x k hj,
    ha,mul_inv_rev,Units.val_mul,map_mul,Module.End.mul_apply,mul_assoc]

theorem zeroP (r : ℕ)
    {μ ν : (G A n → ℂ) →ₗ[ℂ] ℂ} (hμ : avg (T (r-1)) μ) (hν : avg (R r) ν)
    (hz : ∀ v, ν (fun u => e (π u v)) = 0) (v : V) :
    P ψ π e (r+1) (pair μ ν (fun u t => u*t)) v = 0 := by
  change μ (fun t => ν (fun u => wt ψ π e (r+1) v (u*t))) = 0
  apply hμ.2.1
  intro t ht
  calc
    _ = ν (fun u => ((ψ (adj (r+1) t))⁻¹ : ℂˣ).val * e (π u (π t v))) := by
      apply agree hν
      intro u hu
      simp only [wt,mulAdj _ (rad r hu).1 ht.1,(rad r hu).2,zero_add,
        map_mul,Module.End.mul_apply]
    _ = _ := by rw [smulM,hz,mul_zero]

theorem finalP (ha : ∀ x y, ψ (x+y) = ψ x * ψ y)
    {μ : (G A n → ℂ) →ₗ[ℂ] ℂ} (hμ : avg N μ) (u : G A n) (hu : N u) (v : V) :
    P ψ π e 1 μ (π u v) = (ψ (adj 1 u) : ℂ) * P ψ π e 1 μ v := by
  change μ _ = _ * μ (wt _ _ _ _ _)
  rw [← hμ.2.2 u hu (wt ψ π e 1 v),← smulM]
  apply agree hμ
  intro x hx
  simp only [wt,mulAdj 1 hx hu,ha,mul_inv_rev,map_mul,Module.End.mul_apply,
    ← mul_assoc,← Units.val_mul,mul_inv_cancel,one_mul]
end MG
end

section
namespace MG
theorem test {F A V : Type} [Field F] [CommRing A] [Algebra F A]
    [TopologicalSpace A] [IsTopologicalRing A] [AddCommGroup V] [Module ℂ V] {n : ℕ}
    (ψ : A → ℂˣ) (π : Representation ℂ (G A n) V) (e : V →ₗ[ℂ] ℂ)
    (ht : IsLocallyConstant ψ) (ha : ∀ x y, ψ (x+y) = ψ x * ψ y)
    (hj : ∀ x : A, (∀ a : F, ψ (algebraMap F A a * x) = 1) ↔ x ∈ Set.range (algebraMap F A))
    (hs : ∀ v : V, ∃ B : Set (Mat A n), IsOpen B ∧ 1 ∈ B ∧
      ∀ u : G A n, N u → u.val ∈ B → π u v = v)
    (he : ∀ g, Rat F g → N g → ∀ v, e (π g v) = e v)
    (r : ℕ) (v : V) : Good F (fun u => ((ψ (adj r u))⁻¹ : ℂˣ).val * e (π u v)) := by
  classical
  have hz (a : F) : ψ (algebraMap F A a) = 1 := by
    simpa only [map_one,one_mul] using (hj (algebraMap F A a)).mpr ⟨a,rfl⟩ 1
  have h0 : ψ 0 = 1 := by simpa only [map_zero] using hz 0
  have hh (j : Fin n) (i : Fin j.val) (a : A) (h : ψ a = 1) :
      ψ (adj r (root j i a)) = 1 := by
    rw [root,colAdj j _ r (Nat.zero_lt_of_lt i.isLt)]
    split
    · rw [Pi.single_apply]
      split <;> assumption
    · exact h0
  constructor
  · intro j i a x hx
    have hrat : Rat F (root j i (algebraMap F A a)) := by
      have eq : (Pi.single i (algebraMap F A a) : Fin j.val → A) =
          (fun l => algebraMap F A ((Pi.single i a : Fin j.val → F) l)) := by
        funext l
        by_cases h : l = i <;> simp [Pi.single_apply,h]
      rw [root,eq]
      exact colRat _ _ _
    have hn : N (root j i (algebraMap F A a)) := colN _ _
    dsimp only
    rw [map_mul,Module.End.mul_apply,he _ hrat hn,mulAdj r hn hx,ha,hh _ _ _ (hz a),one_mul]
  · intro j i
    obtain ⟨B,hB,h1,h⟩ := hs v
    let η := fun a : A => (root j i a).val
    have hc : Continuous η := by
      apply (colCont j).comp (show Continuous (fun a : A => Pi.single i a) from ?_)
      apply continuous_pi
      intro l
      by_cases h : l = i <;> simp [Pi.single_apply,h] <;> fun_prop
    have h1' : η 0 ∈ B := by simpa [η,root,colZero] using h1
    refine ⟨η ⁻¹' B ∩ {a | ψ a = 1},(hB.preimage hc).inter (ht.isOpen_fiber _),⟨h1',h0⟩,?_⟩
    intro x hx a ha'
    have hn : N (root j i a) := colN _ _
    dsimp only
    rw [map_mul,Module.End.mul_apply,h _ hn ha'.1,mulAdj r hx hn,ha,hh j i a ha'.2,mul_one]

end MG

end

section
namespace MG
open scoped Classical
variable {A F V : Type} [CommRing A] [Nontrivial A] [Field F] [Algebra F A]
    {n : ℕ} [AddCommGroup V] [Module ℂ V]

theorem projStep (ψ : A → ℂˣ) (π : Representation ℂ (G A n) V)
    (ha : ∀ x y, ψ (x+y) = ψ x * ψ y) (hne : ∃ x, ψ x ≠ 1)
    (j : Fin n) (hj : 0 < j.val) {e d : V → ℂ} (he : ExpG ψ π F j hj e d)
    (hd : ∀ g, Rat F g → Rows (j.val-1) g → ∀ v, d (π g v) = d v)
    (hn : ∀ g, Rat F g → N g → ∀ v, d (π g v) = d v)
    {ν : ((Fin j.val → A) → ℂ) →ₗ[ℂ] ℂ} (hν : plus ν) (v : V) :
    ν (fun x => ((ψ (x ⟨j.val-1,by omega⟩))⁻¹ : ℂˣ).val * e (π (col j x) v)) = d v := by
  classical
  obtain ⟨h,hh,hf,expn⟩ := he
  let z : Fin j.val := ⟨j.val-1,by omega⟩
  let b : NZ F j.val := ⟨Pi.single z 1,by
    intro h
    have := congrFun h z
    simp at this⟩
  let χ := fun (a : NZ F j.val) (x : Fin j.val → A) =>
    ψ (∑ i, algebraMap F A (a.val i)*x i)
  have eb (x : Fin j.val → A) : χ b x = ψ (x z) := by
    simp [χ,b,Pi.single_apply,apply_ite (algebraMap F A),ite_mul]
  let r := tag j z
  have rb : r.val = j.val-1 := rfl
  have db : d (π (h b) v) = d v := by
    have eq (k : Fin n) (hk : k.val ≤ r.val) :
        (h b).val r k = (1 : G A n).val r k := by
      let i : Fin j.val := ⟨k.val,by omega⟩
      change (h b).val (tag j z) (tag j i) = (1 : Mat A n) (tag j z) (tag j i)
      rw [(hh b).2.2.1 i]
      by_cases iz : i = z
      · rw [iz]; simp [b]
      have ne : tag j z ≠ tag j i := by
        intro hn
        exact iz (Fin.ext (congrArg (fun l : Fin n => l.val) hn.symm))
      simp [b,Pi.single_apply,iz,Matrix.one_apply_ne ne]
    obtain ⟨u,t,ru,nu,rt,st,hb⟩ := rowSplit (r:=r) (hh b).1 ratOne
      (by rw [show r.val+1=j.val by omega];exact (hh b).2.1) rowsOne eq
    rw [hb,mul_one,map_mul,Module.End.mul_apply,hn u ru nu,hd t rt st]
  let f := fun (a : NZ F j.val) (x : Fin j.val → A) =>
    ((ψ (x z))⁻¹ : ℂˣ).val * ((χ a x).val * d (π (h a) v))
  have zero (a : NZ F j.val) (ne : a ≠ b) : ν (f a) = 0 := by
    have hh' : ¬ ∀ x, χ a x = ψ (x z) :=
      fun hh' => ne (Subtype.ext (freqInj ψ ha hne a.val b.val (fun x => (hh' x).trans (eb x).symm)))
    obtain ⟨y,ny⟩ := not_forall.mp hh'
    let c : ℂ := ((ψ (y z))⁻¹ : ℂˣ).val * (χ a y).val
    have nc : c ≠ 1 := by
      intro eq
      have p : (ψ (y z))⁻¹ * χ a y = 1 := Units.ext eq
      exact ny (inv_mul_eq_one.mp p).symm
    have tr : (fun x => f a (x+y)) = fun x => c * f a x := by
      funext x
      simp only [f,c,χ,Pi.add_apply,mul_add,Finset.sum_add_distrib,ha,mul_inv,Units.val_mul]
      ring
    have t := hν.2 y (f a)
    rw [tr,smulM] at t
    exact (mul_eq_zero.mp (show (c-1)*ν (f a) = 0 by rw [sub_mul,one_mul,t,sub_self])).resolve_left
      (sub_ne_zero.mpr nc)
  let S := insert b (hf v).toFinset
  have changeSum :
      (fun x => ((ψ (x z))⁻¹ : ℂˣ).val * e (π (col j x) v)) = ∑ a ∈ S, f a := by
    funext x
    rw [Finset.sum_apply,expn,mul_finsum]
    apply finsum_eq_sum_of_support_subset
    intro a hne'
    apply Finset.mem_insert_of_mem
    apply (hf v).mem_toFinset.mpr
    change d (π (h a) v) ≠ 0
    intro eq
    exact hne' (by simp [eq])
  have fb : f b = fun _ => d v := by
    funext x
    simp only [f,eb,db,← mul_assoc,← Units.val_mul,inv_mul_cancel,Units.val_one,one_mul]
  rw [changeSum,map_sum,Finset.sum_eq_single_of_mem b (Finset.mem_insert_self _ _)
    (fun a _ ne => zero a ne),fb,constM hν.1]
end MG

end

section
namespace MG
variable {A F V : Type} [CommRing A] [Nontrivial A] [Field F] [Algebra F A]
  {n : ℕ} [AddCommGroup V] [Module ℂ V]
  [TopologicalSpace A] [T2Space A] [IsTopologicalRing A]
theorem recover (p : ℕ) [Fact p.Prime] [CharP A p] (ψ : A → ℂˣ)
    (π : Representation ℂ (G A n) V) (e : ℕ → V →ₗ[ℂ] ℂ)
    (ha : ∀ x y, ψ (x+y) = ψ x * ψ y) (hne : ∃ x, ψ x ≠ 1)
    (hn : 2 ≤ n)
    (he : ∀ j : Fin n, ∀ g, Rat F g → N g → ∀ v, e j.val (π g v) = e j.val v)
    (hp : ∀ j : Fin n, ∀ g, Rat F g → Rows j.val g → ∀ v, e j.val (π g v) = e j.val v)
    (hd : ∀ j : Fin n, ∀ hj : 0 < j.val, ExpG ψ π F j hj (e j.val) (e (j.val-1))) :
    ∃ μ, avg (T (A:=A) (n:=n) 0) μ ∧ P ψ π (e (n-1)) 1 μ = e 0 := by
  have all (r : ℕ) (hr : r < n) :
      ∃ μ, avg (T (A:=A) (n:=n) r) μ ∧ P ψ π (e (n-1)) (r+1) μ = e r := by
    induction d : n-r generalizing r with
    | zero => omega
    | succ d ih =>
      by_cases h : n ≤ r+1
      · let μ : (G A n → ℂ) →ₗ[ℂ] ℂ := LinearMap.proj 1
        have h1 : T r (1 : G A n) := ⟨oneN,fun _ _ _ => rfl⟩
        have hμ : avg (T r) μ :=
          ⟨rfl,fun f hf => hf _ h1,fun u hu f => congrArg f (by rw [topLayer _ _ h hu,one_mul])⟩
        refine ⟨μ,hμ,?_⟩
        ext v
        change wt ψ π (e (n-1)) (r+1) v 1 = _
        have h0 : adj (r+1) (1 : G A n) = 0 := (rad r (u:=1) (fun _ _ _ => rfl)).2
        simp [wt,h0,beta ψ ha,show n-1 = r by omega]
      obtain ⟨μ,hμ,ef⟩ := ih (r+1) (by omega) (by omega)
      let j : Fin n := ⟨r+1,by omega⟩
      have hj : 0 < j.val := by simp [j]
      obtain ⟨ν,h1,h2⟩ := mean p A j.val
      have hv : plus ν := ⟨h1,h2⟩
      refine ⟨_,addAvg j hj hμ hv,?_⟩
      ext v
      have z := colP ψ π (e (n-1)) ha j hj j.val le_rfl (by omega) hμ ν v
      change P ψ π (e (n-1)) (j.val+1) μ = e j.val at ef
      simp only [ef,le_refl,if_true] at z
      exact z.trans (projStep ψ π ha hne j hj (hd j hj) (hp ⟨r,by omega⟩)
        (he ⟨r,by omega⟩) hv v)
  exact all 0 (by omega)
end MG
end


open Matrix
namespace MG
variable {A F V : Type} [CommRing A] [Field F] [Algebra F A]
  [AddCommGroup V] [Module ℂ V] {n r : ℕ}
private def rect (r : ℕ) (x : Mat A n) : Mat A n :=
  Matrix.of fun i l => if r ≤ i.val ∨ l.val < r then 0 else x i l

private lemma rectMul (r : ℕ) (x y : Mat A n) : rect r x * rect r y = 0 := by
  ext i l
  rw [Matrix.mul_apply,Matrix.zero_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hh : k.val < r
  · simp [rect,hh]
  simp [rect,not_lt.mp hh]

private def box (r : ℕ) (x : Mat A n) : G A n :=
  ⟨1 + rect r x,1 - rect r x,by rw [add_mul,one_mul,mul_sub,mul_one,rectMul]; abel,
   by rw [sub_mul,one_mul,mul_add,mul_one,rectMul]; abel⟩

private lemma boxR (r : ℕ) (x : Mat A n) : R r (box r x) := by
  intro i l h
  simp [box,rect,h]

private lemma boxAdd (r : ℕ) (x y : Mat A n) : box r (x+y) = box r x * box r y := by
  apply Units.ext
  change 1 + rect r (x+y) = (1+rect r x)*(1+rect r y)
  rw [add_mul,one_mul,mul_add,mul_one,rectMul]
  ext i l
  simp only [Matrix.add_apply,rect,Matrix.of_apply,Matrix.zero_apply]
  split <;> abel

private lemma rN {u : G A n} (h : R r u) : N u := by
  intro i l hle
  exact h i l (by omega)

private lemma boxSurj {u : G A n} (h : R r u) : ∃ x, box r x = u := by
  refine ⟨u.val - 1,Units.ext ?_⟩
  ext i l
  simp only [box,rect,Matrix.add_apply,Matrix.sub_apply,Matrix.of_apply]
  split
  · rename_i hh; rw [h i l hh,add_zero]
  abel

private lemma rComm {u v : G A n} (hu : R r u) (hv : R r v) : u*v = v*u := by
  obtain ⟨x,rfl⟩ := boxSurj hu
  obtain ⟨y,rfl⟩ := boxSurj hv
  rw [← boxAdd,add_comm,boxAdd]

private def front (r : ℕ) (h : G A n) := ∀ i l : Fin n, l.val < r →
    h.val i l = (1 : Mat A n) i l

private lemma frontInv {h : G A n} (hf : front r h) : front r h⁻¹ := by
  intro i l hl
  have e : ((h⁻¹).val * h.val) i l = (h⁻¹).val i l := by
    simp [Matrix.mul_apply,fun a => hf a l hl,Matrix.one_apply]
  rw [Units.inv_mul] at e
  exact e.symm

private lemma rConj {h u : G A n} (hf : front r h) (hu : R r u) : R r (h*u*h⁻¹) := by
  obtain ⟨x,rfl⟩ := boxSurj hu
  have hh : h.val * rect r x = rect r x := by
    ext i l
    conv_rhs => rw [← Matrix.one_mul (rect r x)]
    rw [Matrix.mul_apply,Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : k.val < r
    · rw [hf i k hk]
    simp [rect,not_lt.mp hk]
  intro i l hil
  change (h.val*(1+rect r x)*(h⁻¹).val) i l = _
  rw [mul_add,mul_one,hh,add_mul,Units.mul_inv,Matrix.add_apply,add_eq_left,Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  rcases hil with hi|hl
  · simp [rect,hi]
  rw [frontInv hf k l hl]
  by_cases ek : k = l
  · subst k; simp [rect,hl]
  simp [Matrix.one_apply,ek]

private lemma rMean (p : ℕ) [Fact p.Prime] [CharP A p] (r n : ℕ) :
    ∃ μ, avg (R (A := A) (n := n) r) μ := by
  classical
  let d := Fintype.card (Fin n × Fin n)
  let e := Fintype.equivFin (Fin n × Fin n)
  let b : (Fin d → A) → Mat A n := fun x i l => x (e (i,l))
  obtain ⟨μ,h1,h2⟩ := mean p A d
  refine ⟨shift μ (fun x => box r (b x)),h1,?_,?_⟩
  · intro f hf
    change μ (fun x => f (box r (b x))) = 0
    rw [show (fun x => f (box r (b x))) = 0 from funext fun x => hf _ (boxR _ _),map_zero]
  intro u hu f
  obtain ⟨y,rfl⟩ := boxSurj hu
  let a : Fin d → A := fun t => y (e.symm t).1 (e.symm t).2
  have hb (x) : b (x+a) = b x + y := by ext i l; rw [Matrix.add_apply]; simp [b,a]
  have eq := h2 a (fun x => f (box r (b x)))
  simp only [hb,boxAdd] at eq
  exact eq

private lemma rFinite [TopologicalSpace A] [IsTopologicalRing A]
    (hc : ∃ C : Set A, IsCompact C ∧ ∀ x : A, ∃ a : F, x - algebraMap F A a ∈ C)
    (π : Representation ℂ (G A n) V) (v : V)
    (hs : ∃ B : Set (Mat A n), IsOpen B ∧ 1 ∈ B ∧ ∀ u : G A n, N u → u.val ∈ B → π u v = v)
    {Y : Type} (H : V → Y)
    (hr : ∀ u, R r u → Rat F u → ∀ w, H (π u w) = H w) :
    ((fun u => H (π u v)) '' {u | R r u}).Finite := by
  classical
  obtain ⟨B,hB,h0,hb⟩ := hs
  obtain ⟨C,hC,hc⟩ := hc
  let K : Set (Mat A n) := {x | ∀ i l, x i l ∈ C}
  have hk : IsCompact K := by
    exact isCompact_pi_infinite (fun _ => isCompact_pi_infinite (fun _ => hC))
  let L := fun x : Mat A n => H (π (box r x) v)
  have lc : IsLocallyConstant L := by
    intro S
    apply isOpen_iff_forall_mem_open.mpr
    intro x hx
    have ct : Continuous (fun y : Mat A n => (box r (y-x)).val) := by
      apply continuous_matrix
      intro i l
      simp only [box,rect,Matrix.add_apply,Matrix.of_apply,Matrix.sub_apply]
      split <;> fun_prop
    refine ⟨_,?_,hB.preimage ct,?_⟩
    · intro y hy
      change L y ∈ S
      have eq : L y = L x := by
        have ee := hb _ (rN (boxR r (y-x))) hy
        unfold L
        conv_lhs => rw [show y = x + (y-x) by abel] 
        rw [boxAdd,map_mul,Module.End.mul_apply,ee]
      rw [eq];exact hx
    · change (box r (x-x)).val ∈ B
      rw [sub_self,show (box r (0 : Mat A n)).val = 1 by
        ext i l; simp [box,rect]]
      exact h0
  haveI := isCompact_iff_compactSpace.mp hk
  refine (show IsLocallyConstant (fun x : K => L x.val) from
    fun s => (lc s).preimage continuous_subtype_val).range_finite.subset ?_
  rintro _ ⟨u,hu,rfl⟩
  obtain ⟨x,rfl⟩ := boxSurj hu
  choose a ha using fun i l => hc (x i l)
  let z : Mat A n := fun i l => algebraMap F A (a i l)
  have rat : Rat F (box r z) := by
    intro i l
    refine ⟨(1 : Mat F n) i l + (if r ≤ i.val ∨ l.val < r then 0 else a i l),?_⟩
    simp [box,rect,z,Matrix.one_apply,apply_ite (algebraMap F A)]
  refine ⟨⟨x-z,ha⟩,?_⟩
  change H (π (box r (x-z)) v) = H (π (box r x) v)
  rw [← hr (box r z) (boxR _ _) rat (π (box r (x-z)) v),← Module.End.mul_apply,
    ← map_mul,← boxAdd,show z + (x-z) = x by abel]

private def cut (r : ℕ) {m : ℕ} (x : Fin m → A) : Fin m → A :=
  fun i => if i.val < r then x i else 0

private lemma rCol (j : Fin n) (hj : r ≤ j.val) (x : Fin j.val → A) :
    R r (col j (cut r x)) := by
  intro i l hi
  rw [colVal]
  by_cases hl : l = j
  · subst l
    simp [pad,cut,show ¬ i.val < r by omega]
  simp [hl]

private lemma rChar [Nontrivial A] {m : ℕ} (a : Fin m → F) (r : ℕ)
    (ψ : A → ℂˣ) (ha : ∀ x y, ψ (x+y) = ψ x * ψ y)
    (hn : ∃ x, ψ x ≠ 1)
    (ν : ((Fin m → A) → ℂ) →ₗ[ℂ] ℂ) (hν : plus ν) (c : ℂ) :
    ν (fun x => (ψ (∑ i, algebraMap F A (a i) * cut r x i) : ℂ) * c) =
      @ite ℂ (∀ i : Fin m, i.val < r → a i = 0) (Classical.propDecidable _) c 0 := by
  classical
  have hz : ψ 0 = 1 := by
    have h := ha 0 0
    rw [zero_add] at h
    exact mul_left_cancel (show ψ 0 * ψ 0 = ψ 0 * 1 by rw [← h,mul_one])
  split
  · rename_i hh
    have z (x : Fin m → A) : (∑ i, algebraMap F A (a i) * cut r x i) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases hi : i.val < r
      · simp [hh i hi]
      simp [cut,hi]
    simp only [z,hz,Units.val_one,one_mul]
    exact constM hν.1 c
  rename_i bad
  push Not at bad
  obtain ⟨i,hi,hai⟩ := bad
  obtain ⟨y,hy⟩ := hn
  let u : Fin m → A := Pi.single i (algebraMap F A ((a i)⁻¹) * y)
  let f := fun x : Fin m → A => ∑ t, algebraMap F A (a t) * cut r x t
  have hu : f u = y := by
    unfold f
    rw [Finset.sum_eq_single i]
    · simp [cut,hi,u,← mul_assoc,← map_mul,hai]
    · intro b _ ne
      simp [u,cut,Pi.single_eq_of_ne ne]
    simp
  have add (x : Fin m → A) : f (x+u) = y + f x := by
    rw [← hu]
    unfold f
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases ht : t.val < r <;> simp [cut,ht,mul_add,add_comm]
  let g := fun x => (ψ (f x) : ℂ)*c
  have he : (ψ y : ℂ)*ν g = ν g := by
    rw [← smulM,← hν.2 u g]
    congr 1
    funext x
    simp [g,add,ha,mul_assoc]
  exact (mul_eq_zero.mp (show ((ψ y : ℂ)-1)*ν g = 0 by rw [sub_mul,he,one_mul,sub_self])).resolve_left
    (sub_ne_zero.mpr fun e => hy (Units.ext e))

private lemma rShift {h : G A n} (hf : front r h)
    {μ : (G A n → ℂ) →ₗ[ℂ] ℂ} (hμ : avg (R r) μ) :
    avg (R r) (shift μ (fun x => h*x*h⁻¹)) := by
  refine ⟨hμ.1,fun f z => hμ.2.1 _ (fun x hx => z _ (rConj hf hx)),?_⟩
  intro u hu f
  have he := hμ.2.2 _ (rConj (frontInv hf) hu) (fun x => f (h*x*h⁻¹))
  simp only [inv_inv] at he
  refine Eq.trans ?_ he
  change μ (fun x => f (h*x*h⁻¹*u)) = _
  congr 1
  funext x
  congr 1
  group

private lemma rSwap [TopologicalSpace A] [IsTopologicalRing A]
    (hc : ∃ C : Set A, IsCompact C ∧ ∀ x : A, ∃ a : F, x - algebraMap F A a ∈ C)
    (π : Representation ℂ (G A n) V) (v : V)
    (hs : ∃ B : Set (Mat A n), IsOpen B ∧ 1 ∈ B ∧ ∀ u : G A n, N u → u.val ∈ B → π u v = v)
    (e : V →ₗ[ℂ] ℂ) (he : ∀ g, Rat F g → N g → ∀ w, e (π g w) = e w)
    (j : Fin n) (hj : r ≤ j.val)
    (ν : ((Fin j.val → A) → ℂ) →ₗ[ℂ] ℂ) (hν : plus ν)
    (μ : (G A n → ℂ) →ₗ[ℂ] ℂ) (hμ : avg (R r) μ) :
    μ (fun u => e (π u v)) =
      μ (fun u => ν (fun x => e (π (col j (cut r x)) (π u v)))) := by
  classical
  let H := fun w : V => fun x : Fin j.val → A => e (π (col j (cut r x)) w)
  have hi (u : G A n) (hu : R r u) (hr : Rat F u) (w : V) : H (π u w) = H w := by
    funext x
    unfold H
    rw [← Module.End.mul_apply,← map_mul,rComm (rCol j hj x) hu,
      map_mul,Module.End.mul_apply,he u hr (rN hu)]
  let J := fun u : G A n => if R r u then H (π u v) else 0
  have hJ : (Set.range J).Finite := by
    refine ((rFinite hc π v hs H hi).insert 0).subset ?_
    rintro _ ⟨u,rfl⟩
    by_cases hu : R r u
    · exact Or.inr ⟨u,hu,by simp [J,hu]⟩
    exact Or.inl (by simp [J,hu])
  have ev (x : Fin j.val → A) :
      μ (fun u => J u x) = μ (fun u => e (π u v)) := by
    refine Eq.trans ?_ (hμ.2.2 _ (rCol j hj x) (fun u => e (π u v)))
    apply agree hμ
    intro u hu
    simp only [J,if_pos hu,H,rComm hu (rCol j hj x),map_mul,Module.End.mul_apply]
  refine Eq.trans ?_ (show μ (fun u => ν (J u)) = _ from
    agree hμ (fun u hu => by simp only [J,if_pos hu,H]))
  rw [← exch ν μ J hJ]
  simp only [ev]
  exact (constM hν.1 _).symm

private lemma rSum [TopologicalSpace A] [IsTopologicalRing A]
    (hc : ∃ C : Set A, IsCompact C ∧ ∀ x : A, ∃ a : F, x - algebraMap F A a ∈ C)
    (π : Representation ℂ (G A n) V) (v : V)
    (hs : ∃ B : Set (Mat A n), IsOpen B ∧ 1 ∈ B ∧ ∀ u : G A n, N u → u.val ∈ B → π u v = v)
    {Y : Type} (H : V → Y → ℂ) (fin : ∀ w, (Function.support (H w)).Finite)
    (hr : ∀ u, R r u → Rat F u → ∀ w, H (π u w) = H w)
    (μ : (G A n → ℂ) →ₗ[ℂ] ℂ) (hμ : avg (R r) μ)
    (hz : ∀ a, μ (fun u => H (π u v) a) = 0) :
    μ (fun u => ∑ᶠ a, H (π u v) a) = 0 := by
  classical
  have fh := rFinite hc π v hs H hr
  have ff := fh.biUnion (t := Function.support) (by
    rintro _ ⟨u,_,rfl⟩
    exact fin _)
  let S := ff.toFinset
  suffices μ (fun u => ∑ᶠ a, H (π u v) a) =
      μ (∑ a ∈ S, fun u => H (π u v) a) by rw [this,map_sum]; simp [hz]
  apply agree hμ
  intro u hu
  rw [Finset.sum_apply]
  apply finsum_eq_sum_of_support_subset
  intro a ha
  exact ff.mem_toFinset.mpr (Set.mem_biUnion ⟨u,hu,rfl⟩ ha)

variable [Nontrivial A]
  [TopologicalSpace A] [IsTopologicalRing A]

theorem rAverage (p : ℕ) [Fact p.Prime] [CharP A p]
    (ψ : A → ℂˣ) (π : Representation ℂ (G A n) V) (e : ℕ → V →ₗ[ℂ] ℂ)
    (hc : ∃ C : Set A, IsCompact C ∧ ∀ x : A, ∃ a : F, x - algebraMap F A a ∈ C)
    (ha : ∀ x y, ψ (x+y) = ψ x * ψ y)
    (hn : ∃ x, ψ x ≠ 1)
    (hs : ∀ v : V, ∃ B : Set (Mat A n), IsOpen B ∧ 1 ∈ B ∧ ∀ u : G A n, N u → u.val ∈ B → π u v = v)
    (he : ∀ j : Fin n, ∀ g, Rat F g → N g → ∀ v, e j.val (π g v) = e j.val v)
    (hd : ∀ j : Fin n, ∀ hj : 0 < j.val, ∃ h : {a : Fin j.val → F // a ≠ 0} → G A n,
      (∀ a, Rat F (h a) ∧ Rows j.val (h a) ∧
        (∀ i : Fin j.val, (h a).val (tag j ⟨j.val-1,by omega⟩) (tag j i) = algebraMap F A (a.val i)) ∧
        (∀ (i l : Fin n), l.val+1 < j.val → (∀ hl : l.val < j.val, a.val ⟨l.val,hl⟩ = 0) →
          (h a).val i l = (1 : Mat A n) i l)) ∧
      (∀ v, (Function.support fun a => e (j.val-1) (π (h a) v)).Finite) ∧
      (∀ v x, e j.val (π (col j x) v) = ∑ᶠ a, (ψ (∑ i, algebraMap F A (a.val i) * x i) : ℂ) *
        e (j.val-1) (π (h a) v)))
    (r : ℕ) (hr : 0 < r) (hrn : r < n) :
    ∃ μ, avg (R (A := A) (n := n) r) μ ∧ ∀ v, μ (fun u => e (n-1) (π u v)) = 0 := by
  classical
  have claim (m : ℕ) (hm : m < n) (hmr : r ≤ m)
      (μ : (G A n → ℂ) →ₗ[ℂ] ℂ) (hμ : avg (R r) μ) (v : V) :
      μ (fun u => e m (π u v)) = 0 := by
    induction m using Nat.strong_induction_on generalizing μ v with
    | ind m ih =>
      let j : Fin n := ⟨m,hm⟩
      have hj : 0 < j.val := by change 0 < m; omega
      let Y := {a : Fin j.val → F // a ≠ 0}
      obtain ⟨h,hh,fin,dec⟩ := hd j hj
      let pass := fun a : Y => ∀ l : Fin j.val, l.val < r → a.val l = 0
      have gt (a : Y) (pa : pass a) : r < j.val := by
        by_contra! hle
        exact a.property (funext fun i => pa i (lt_of_lt_of_le i.isLt hle))
      have hf (a : Y) (pa : pass a) : front r (h a) := by
        intro i l hl
        exact (hh a).2.2.2 i l (by have := gt a pa;omega) (fun hlt => pa ⟨_,hlt⟩ hl)
      let H := fun w : V => fun a : Y =>
        if pass a then e (j.val-1) (π (h a) w) else 0
      have hf₂ (w : V) : Function.support (H w) ⊆
          Function.support (fun a => e (j.val-1) (π (h a) w)) := by
        intro a ha
        by_cases pa : pass a
        · simpa [Function.mem_support,H,pa] using ha
        simp [Function.mem_support,H,pa] at ha
      obtain ⟨ν,h1,h2⟩ := mean p A j.val
      have step (w : V) :
          ν (fun x => e j.val (π (col j (cut r x)) w)) = ∑ᶠ a, H w a := by
        let S := (fin w).toFinset
        let g := fun a : Y => fun x : Fin j.val → A =>
          (ψ (∑ i, algebraMap F A (a.val i) * cut r x i) : ℂ) * e (j.val-1) (π (h a) w)
        have eq : (fun x => e j.val (π (col j (cut r x)) w)) = ∑ a ∈ S, g a := by
          funext x
          rw [dec,Finset.sum_apply]
          apply finsum_eq_sum_of_support_subset
          intro a ha
          exact (fin w).mem_toFinset.mpr (right_ne_zero_of_mul ha)
        rw [eq,map_sum,finsum_eq_sum_of_support_subset (H w)
          (s := S) (fun a ha => (fin w).mem_toFinset.mpr (hf₂ w ha))]
        refine Finset.sum_congr rfl fun a _ => ?_
        have ch := rChar a.val r ψ ha hn ν ⟨h1,h2⟩ (e (j.val-1) (π (h a) w))
        refine ch.trans ?_
        unfold H pass
        split_ifs <;> rfl
      change μ (fun u => e j.val (π u v)) = 0
      rw [rSwap hc π v (hs v) (e j.val) (he j) j hmr ν ⟨h1,h2⟩ μ hμ]
      simp only [step]
      refine rSum hc π v (hs v) H (fun w => (fin w).subset (hf₂ w)) ?_ μ hμ ?_
      · intro u hu ru w
        funext a
        unfold H
        split
        · rename_i pa
          have inv := he ⟨j.val-1,by omega⟩ _ (ratMul (ratMul (hh a).1 ru) (ratInv (hh a).1))
            (rN (rConj (hf a pa) hu)) (π (h a) w)
          rw [← Module.End.mul_apply,← map_mul,inv_mul_cancel_right] at inv
          rw [← Module.End.mul_apply,← map_mul]
          exact inv
        rfl
      intro a
      by_cases pa : pass a
      · have hgt := gt a pa
        have hh' := ih (j.val-1) (by change j.val-1 < j.val; omega) (by omega) (by omega)
          _ (rShift (hf a pa) hμ) (π (h a) v)
        change μ (fun u => e (j.val-1) (π (h a*u*(h a)⁻¹) (π (h a) v))) = 0 at hh'
        simp only [← Module.End.mul_apply,← map_mul,inv_mul_cancel_right] at hh'
        simpa only [H,if_pos pa,← Module.End.mul_apply,← map_mul] using hh'
      simp only [H,if_neg pa]
      exact map_zero μ
  obtain ⟨μ,hμ⟩ := rMean (A := A) p r n
  exact ⟨μ,hμ,claim (n-1) (by omega) (by omega) μ hμ⟩
end MG

set_option maxHeartbeats 1600000 in
theorem Conjectures.LanglandsBridges.V4GlMirabolicFourierSynthesis : (by
  classical
  exact
    ∀ (p n : ℕ) [Fact p.Prime] (F A V : Type)
      [Field F] [CharP F p] [CommRing A] [Nontrivial A] [Algebra F A]
      [TopologicalSpace A] [T2Space A] [IsTopologicalRing A]
      [AddCommGroup V] [Module ℂ V],
    let M := Matrix (Fin n) (Fin n) A
    let G := Mˣ
    let j := algebraMap F A
    let rat := fun g : G => ∀ i h, g.val i h ∈ Set.range j
    let N := fun g : G => ∀ i h, h ≤ i → g.val i h = (1 : M) i h
    let P := fun g : G => rat g ∧ ∀ i h : Fin n,
      i.val + 1 = n → g.val i h = (1 : M) i h
    let reps := fun S : Set G => (∀ g ∈ S, P g) ∧
      ∀ g, P g → ∃! s : G, s ∈ S ∧ N (g*s⁻¹)
    let R := fun (r : ℕ) (g : G) => ∀ i h : Fin n,
      (r ≤ i.val ∨ h.val < r) → g.val i h = (1 : M) i h
    let avg := fun (H : G → Prop) (μ : (G → ℂ) →ₗ[ℂ] ℂ) =>
      μ (fun _ => 1) = 1 ∧ (∀ f, (∀ g, H g → f g = 0) → μ f = 0) ∧
      (∀ u, H u → ∀ f, μ (fun x => f (x*u)) = μ f)
    ∀ (ψ : A → ℂˣ) (π : Representation ℂ G V) (W : V →ₗ[ℂ] ℂ),
    let θ := fun u : G => ψ (∑ i : Fin n, ∑ h : Fin n,
      if i.val + 1 = h.val then u.val i h else 0)
    2 ≤ n → (∃ C : Set A, IsCompact C ∧ ∀ x : A, ∃ a : F, x - j a ∈ C) →
    IsLocallyConstant ψ → (∀ x y, ψ (x+y) = ψ x * ψ y) →
    (∀ x : A, (∀ a : F, ψ (j a * x) = 1) ↔ x ∈ Set.range j) →
    (∀ v : V, ∃ B : Set M, IsOpen B ∧ 1 ∈ B ∧ ∀ u : G, N u → u.val ∈ B → π u v = v) →
    (∃ x, ψ x ≠ 1) → W ≠ 0 →
    (∀ u, N u → ∀ v, W (π u v) = (θ u : ℂ) * W v) →
    (∃ S, reps S) ∧
    ∃ e : V →ₗ[ℂ] ℂ, e ≠ 0 ∧
      (∀ S : Set G, reps S → ∀ v : V,
        Set.Finite {s : S | W (π s.val v) ≠ 0} ∧ e v = ∑ᶠ s : S, W (π s.val v)) ∧
      (∀ g, P g → ∀ v, e (π g v) = e v) ∧
      (∀ r : ℕ, 0 < r → r < n → ∃ μ, avg (R r) μ ∧ ∀ v, μ (fun u => e (π u v)) = 0) ∧
      (∃ μ, avg N μ) ∧
      ∀ μ, avg N μ → ∀ v, W v = μ (fun u => ((θ u)⁻¹ : ℂˣ).val * e (π u v))) := by
  classical
  intro p n _ F A V _ _ _ _ _ _ _ _ _ _ M G j rat N P reps R avg ψ π W θ hn hc ht ha hj hs hne hW hw
  haveI : CharP A p := charP_of_injective_algebraMap (algebraMap F A).injective p
  have hN : MG.T (A:=A) (n:=n) 0 = N := by
    funext g; apply propext
    exact ⟨fun h => h.1,fun h => ⟨h, fun i t ht' => h i t (by omega)⟩⟩
  have hθ : θ = fun u => ψ (MG.adj 1 u) := by
    funext g
    unfold θ MG.adj
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro t _
    split_ifs <;> first | rfl | omega
  rw [hθ] at hw ⊢
  have ex (r : ℕ) : ∃ L : V →ₗ[ℂ] ℂ, r < n → MG.Realizes π W F r L := by
    by_cases h : r < n
    · obtain ⟨L,hL⟩ := MG.realAll (p:=p) ψ π W hw hc ha hj hne hs r h
      exact ⟨L,fun _ => hL⟩
    exact ⟨0,fun h' => (h h').elim⟩
  choose e he using ex
  have he₀ : e 0 = W := by
    obtain ⟨X,s,h,_,eq⟩ := he 0 (by omega)
    obtain ⟨Y,t,h',_,eq'⟩ := MG.realZero (F:=F) π W
    ext v
    exact (eq v).trans ((MG.sumSame ψ π W hj hw h h' v).trans (eq' v).symm)
  have hp (j : Fin n) := MG.realP ψ π W hw hj (he j.val j.isLt)
  have heN (j : Fin n) := MG.realN ψ π W hw hj (he j.val j.isLt)
  have hd (j : Fin n) (hj' : 0 < j.val) := MG.realStep (p:=p) ψ π W hw hc ha hj hne hs
    j hj' (he j.val j.isLt) (he (j.val-1) (by omega))
  let m : Fin n := ⟨n-1,by omega⟩
  obtain ⟨X,s,hsec,hfin,eq⟩ := he (n-1) m.isLt
  obtain ⟨μ,hμ,recov⟩ := MG.recover p ψ π e ha hne hn heN hp hd
  rw [he₀] at recov
  have hμ' : MG.avg MG.N μ := by rw [hN] at hμ; exact hμ
  have value (v : V) : W v = μ (MG.wt ψ π (e (n-1)) 1 v) := by
    exact (DFunLike.congr_fun recov v).symm
  refine ⟨⟨Set.range s,MG.repsRange hsec⟩,e (n-1),?_,?_,?_,?_,⟨μ,hμ'⟩,?_⟩
  · intro h
    apply hW
    ext v
    rw [value]
    have z : MG.wt ψ π (e (n-1)) 1 v = 0 := by funext g; simp [MG.wt,h]
    rw [z,map_zero,LinearMap.zero_apply]
  · intro S hS v
    rw [eq v]
    exact MG.repsValue ψ π W hj hw hsec hS v (hfin v)
  · intro g hg
    exact hp m g hg.1 (MG.lastRows.mpr hg.2)
  · exact MG.rAverage (F:=F) p ψ π e hc ha hne hs heN hd
  · intro ν hν v
    have hν' : MG.avg (MG.T 0) ν := by rw [hN]; exact hν
    exact (value v).trans (MG.unique (p:=p) hc
      (MG.test ψ π (e (n-1)) ht ha hj hs (heN m) 1 v) hμ hν')
