import Conjectures.TriangleLogSaving.Gu06.Cost

open Finset Real Filter
open scoped Classical
noncomputable section
namespace RoughH

def filled (n d x : ℕ) (t : ℝ) :=
  d > 0 ∧ n ≤ 4*x ∧ 32*x ≤ 9*n ∧
  (∀ a ∈ ({0,-(n:ℤ),(d:ℤ)-n} : Finset ℤ),
    t^20 < Real.log (((x:ℤ)+a).natAbs.minFac))

private def fourH (n : ℕ) (p : ℕ × ℕ) : Finset ℤ :=
  {0,-(n:ℤ),(p.1:ℤ)-n,(p.2:ℤ)-n}
private def fiveH (n : ℕ) (p : (ℕ × ℕ) × ℕ) : Finset ℤ :=
  {0,(p.2:ℤ),-(n:ℤ),(p.2:ℤ)-n,(p.1.1:ℤ)-n}

private theorem fourC {n m : ℕ} {H : Finset ℕ} (hH : Long n m H)
    {d e : ℕ} (hd : d ∈ H) (he : e ∈ H) (hne : d ≠ e) :
    (fourH n (d,e)).card = 4 ∧ ∀ a ∈ fourH n (d,e), |a| ≤ 2*(n:ℤ) := by
  obtain ⟨-,hd,hd'⟩ := hH d hd
  obtain ⟨-,he,he'⟩ := hH e he
  constructor
  · dsimp [fourH]
    rw [card_insert_of_notMem (by simp; omega), card_insert_of_notMem (by simp; omega),
        card_insert_of_notMem (by simp; omega), card_singleton]
  intro a ha
  simp only [fourH, mem_insert, mem_singleton] at ha
  rw [abs_le]
  omega

private theorem fiveC {n m : ℕ} {H J : Finset ℕ} (hH : Long n m H) (hJ : Times n m J)
    {d e j : ℕ} (hd : d ∈ H) (hj : j ∈ J) :
    (fiveH n ((d,e),j)).card = 5 ∧ ∀ a ∈ fiveH n ((d,e),j), |a| ≤ 2*(n:ℤ) := by
  obtain ⟨-,hd,hd'⟩ := hH d hd
  obtain ⟨hj,hj'⟩ := hJ.1 j hj
  constructor
  · dsimp [fiveH]
    rw [card_insert_of_notMem (by simp; omega), card_insert_of_notMem (by simp; omega),
        card_insert_of_notMem (by simp; omega), card_insert_of_notMem (by simp; omega), card_singleton]
  intro a ha
  simp only [fiveH, mem_insert, mem_singleton] at ha
  rw [abs_le]
  omega

private theorem intoFour {n x d e : ℕ} {t : ℝ}
    (h : filled n d x t) (h' : filled n e x t) :
    x ∈ cloud n (t^20) (fourH n (d,e)) := by
  obtain ⟨-,hx,hy,g⟩ := h
  obtain ⟨-,-,-,g'⟩ := h'
  refine mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩
  intro a ha
  by_cases he : a = (e:ℤ)-n
  · exact g' a (by simp [he])
  exact g a (by simpa [fourH,he] using ha)

private theorem intoFive {n x y d e : ℕ} {t : ℝ} (hxy : x < y)
    (h : filled n d x t) (h' : filled n e y t) :
    x ∈ cloud n (t^20) (fiveH n ((d,e),y-x)) := by
  obtain ⟨-,hx,hy,g⟩ := h
  obtain ⟨-,-,-,g'⟩ := h'
  refine mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩
  intro a ha
  by_cases he : a = ((y-x:ℕ):ℤ)
  · rw [show (x:ℤ)+a = (y:ℤ)+0 by omega]
    exact g' _ (by simp)
  by_cases he' : a = ((y-x:ℕ):ℤ)-n
  · rw [show (x:ℤ)+a = (y:ℤ)+(-(n:ℤ)) by omega]
    exact g' _ (by simp)
  exact g a (by simpa [fiveH,he,he'] using ha)

theorem costPair {n m : ℕ} {t : ℝ} {H J : Finset ℕ} (ht : 1 ≤ t)
    (hH : Long n m H) (hJ : Times n m J) (hb : Cap n t)
    (P : Finset (ℕ × ℕ)) (hP : ∀ p ∈ P, p.2 ∈ H ∧ filled n p.2 p.1 t) :
    ∃ a b : ℕ, P.card ≤ (P.image fun x => x.1 % m).card + a + b ∧
      (a:ℝ)*t^79 ≤ (H.card:ℝ)*H.card*n ∧ (b:ℝ)*t^99 ≤ (H.card:ℝ)*H.card*J.card*n := by
  let K := (H ×ˢ H).filter fun p => p.1 ≠ p.2
  let R := (H ×ˢ H) ×ˢ J
  let f := fun (p : ℕ × ℕ) (x : ℕ) => (x,p.1)
  let g := fun (p : (ℕ × ℕ) × ℕ) (x : ℕ) => (x+p.2,p.1.2)
  let A := K.biUnion fun p => (cloud n (t^20) (fourH n p)).image (f p)
  let B := R.biUnion fun p => (cloud n (t^20) (fiveH n p)).image (g p)
  have ha : (A.card:ℝ)*t^79 ≤ (H.card:ℝ)*H.card*n := by
    have l : (A.card:ℝ)*t^79 ≤ (K.card:ℝ)*n := by
      refine bill K (fourH n) f ht hb 4 (by decide) (by decide) ?_
      rintro ⟨d,e⟩ h
      obtain ⟨h,h'⟩ := mem_filter.mp h
      exact fourC hH (mem_product.mp h).1 (mem_product.mp h).2 h'
    apply l.trans
    have h : K.card ≤ H.card*H.card := by
      simpa only [card_product] using card_filter_le (H ×ˢ H) (fun p => p.1 ≠ p.2)
    gcongr
    exact_mod_cast h
  have hc : (B.card:ℝ)*t^99 ≤ (H.card:ℝ)*H.card*J.card*n := by
    have l : (B.card:ℝ)*t^99 ≤ (R.card:ℝ)*n := by
      refine bill R (fiveH n) g ht hb 5 (by decide) (by decide) ?_
      rintro ⟨⟨d,e⟩,j⟩ h
      exact fiveC hH hJ (mem_product.mp (mem_product.mp h).1).1 (mem_product.mp h).2
    simpa only [R,card_product,Nat.cast_mul] using l
  have far : ∀ x d y e : ℕ, (x,d) ∈ P → (y,e) ∈ P → x < y → x % m = y % m →
      (y,e) ∈ B := by
    intro x d y e hx hy hxy he
    obtain ⟨hd,h1⟩ := hP _ hx
    obtain ⟨he',h2⟩ := hP _ hy
    have hw := hJ.2 x y h1.2.1 h2.2.2.1 hxy he
    refine mem_biUnion.mpr ⟨((d,e),y-x),mem_product.mpr ⟨mem_product.mpr ⟨hd,he'⟩,hw⟩,?_⟩
    exact mem_image.mpr ⟨x,intoFive hxy h1 h2,by dsimp [g]; congr 1; omega⟩
  refine ⟨_,_,?_,ha,hc⟩
  have h := charge P (A ∪ B) (fun p => p.1 % m) (by
    rintro ⟨x,d⟩ hx ⟨y,e⟩ hy he ne
    rcases lt_trichotomy x y with h|h|h
    · exact Or.inr (mem_union_right _ (far _ _ _ _ hx hy h he))
    · subst y
      obtain ⟨hd,h1⟩ := hP _ hx
      obtain ⟨he',h2⟩ := hP _ hy
      have hn : d ≠ e := fun hn => ne (by rw [hn])
      left
      exact mem_union_left _ (mem_biUnion.mpr ⟨(d,e),mem_filter.mpr ⟨mem_product.mpr ⟨hd,he'⟩,hn⟩,
        mem_image.mpr ⟨x,intoFour h1 h2,rfl⟩⟩)
    · exact Or.inl (mem_union_right _ (far _ _ _ _ hy hx h he.symm)))
  rw [add_assoc]
  exact h.trans (Nat.add_le_add_left (card_union_le A B) _)
