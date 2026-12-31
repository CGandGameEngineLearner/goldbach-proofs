import Conjectures.TriangleLogSaving.Gc06.Arena
import Conjectures.TriangleLogSaving.Gc06.Products
import Conjectures.TriangleLogSaving.Gc06.Street

-- Adapted from our GR07 with original credits.
-- Adapted from our GB04 with original credits.
-- Adapted from our GB03 with original credits.
-- Adapted from our GQ03 with original credits.
-- Adapted from our GQ10 with original credits.
-- Adapted from our GQ05 with original credits.
-- Adapted from our private GL06 Values and Revenue, using the GR05 arena.
open Finset Filter Real
open scoped BigOperators Classical Topology
noncomputable section
namespace TileC
open Crown

private lemma shiftCount {n : ℕ} {E : Finset ℕ} {Z : Finset ℤ} (d : ℤ) :
    (∑ x ∈ E, if (n:ℤ)-x-d ∈ Z then (1:ℝ) else 0) =
      ((Z.filter fun y => y+d ∈ mirror n E).card:ℝ) := by
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  congr 1
  apply card_bij (fun (x : ℕ) _ => (n:ℤ)-x-d)
  · intro x hx
    exact mem_filter.mpr ⟨(mem_filter.mp hx).2,x,(mem_filter.mp hx).1,by omega⟩
  · intro x _ y _ e
    omega
  intro y hy
  obtain ⟨hz,x,hx,he⟩ := mem_filter.mp hy
  have hf : (n:ℤ)-x-d = y := by omega
  exact ⟨x,mem_filter.mpr ⟨hx,hf.symm ▸ hz⟩,hf⟩

variable {k N m : ℕ} {v : V k}

private lemma countAux (h : Dry v) : v.R.card ≤ v.aux.card := by
  let b (j : Fin k) := 2*v.s (0,some j)
  let f (j : Fin k) := v.t (.inl j)+b j
  have hb (j : Fin k) : b j ∈ offs v.s (.inl j) :=
    mem_union_left _ (mem_image_of_mem _ (mem_univ 0))
  have hk (j : Fin k) : b j ∈ keys v.s v.S := by
    exact mem_biUnion.mpr ⟨b j,mem_insert_of_mem (mem_biUnion.mpr ⟨.inl j,mem_univ _,hb j⟩),
      mem_image.mpr ⟨0,mem_insert_self _ _,add_zero _⟩⟩
  have ho (j : Fin k) : v.t (.inl j) ∈ v.origins :=
    mem_insert_of_mem (mem_union_right _ (mem_image_of_mem _ (mem_univ _)))
  have hi : Function.Injective f := by
    intro j l e
    exact Sum.inl.inj (h.inj (h.sep _ (ho j) _ (hk j) _ (ho l) _ (hk l) e))
  have hsub : univ.image f ⊆ v.aux := by
    intro x hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hx
    exact mem_biUnion.mpr ⟨.inl j,mem_univ _,mem_image.mpr ⟨_,hb j,rfl⟩⟩
  have hl := card_le_card hsub
  rw [card_image_of_injective _ hi] at hl
  exact card_image_le.trans hl

private lemma countBounds (h : Ready N m v) :
    v.U ⊆ v.L ∧ Disjoint v.U v.R ∧
    11*m + v.R.card ≤ v.L.card ∧ v.L.card ≤ 12*m ∧ v.Z.card ≤ 13*m := by
  obtain ⟨_,hlr,hl,_,hd,_⟩ := spatial h.toDry
  have hsub : v.U ⊆ v.L := subset_union_left.trans hl
  have hpl : v.plain.card = 11*m := by
    rw [V.plain,card_union_of_disjoint h.apart,h.ua,h.ab]
    omega
  have hL : v.L = v.plain ∪ insert v.a v.aux := by
    ext x
    simp only [V.L,V.C,mem_insert,mem_union]
    tauto
  have dis : Disjoint v.plain (insert v.a v.aux) :=
    hd.mono_right (insert_subset_insert v.a subset_union_left)
  have eq := congrArg Finset.card hL
  rw [card_union_of_disjoint dis,hpl] at eq
  have hR := (countAux h.toDry).trans (card_le_card (subset_insert v.a v.aux))
  have hZ : v.Z.card ≤ v.L.card + v.R.card := card_union_le _ _
  have := h.nu
  have := h.nr
  exact ⟨hsub,hlr.mono_left hsub,by omega⟩

private lemma countX (h : Ready N m v) : m ≤ v.X.card ∧ v.X.card ≤ 13*m*2^k := by
  constructor
  · obtain ⟨b,hb⟩ := card_pos.mp (show 0 < (seed v.s).card by rw [seedCard h.hs]; positivity)
    have hi : v.U.image (· + b) ⊆ v.X := by
      intro x hx
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
      exact (products h.toDry).2.1 a (mem_insert_of_mem (mem_union_left _ ha)) b hb
    have := card_le_card hi
    rw [card_image_of_injective _ (add_left_injective b),h.ua] at this
    omega
  · unfold V.X
    refine (card_filter_le _ _).trans (card_biUnion_le.trans ?_)
    have he (x : ℤ) : ((seed v.s).image (x+·)).card = 2^k := by
      rw [card_image_of_injective _ (add_right_injective x),seedCard h.hs]
    simp only [he,sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ (countBounds h).2.2.2.2

private lemma pointCount (h : Ready N m v)
    (hl : ∀ x ∈ v.Z, ∀ d ∈ allF v.s, x+d ∈ mirror v.n v.E)
    (i : Fin 4) (z : ℤ) (hz : z ∈ v.Z) :
    (∑ x ∈ v.E ∩ Bset v.n, ii (full v.s i) ((v.n:ℤ)-x-z)) =
      (2:ℝ)^(k+1) * (1 - if z ∈ v.U then (if i = 3 then 0 else 1) else 0) := by
  have e (d : ℤ) (hd : d ∈ full v.s i) :
      d+z ∈ mirror v.n (v.E ∩ Bset v.n) ↔ z ∉ v.U ∨ i = 3 := by
    have ha : d ∈ allF v.s := mem_biUnion.mpr ⟨i,mem_univ _,hd⟩
    have hi : d ∈ full v.s 3 ↔ i = 3 := by
      constructor
      · intro hh
        obtain ⟨ε,hε⟩ := full_iff.mp hd
        obtain ⟨η,hη⟩ := full_iff.mp hh
        exact (tip_eq h.hs (hε.symm.trans hη)).1
      · rintro rfl
        exact hd
    rw [add_comm,← hi,← h.hits z hz d ha]
    constructor
    · rintro ⟨x,hx,eq⟩
      have p := (mem_filter.mp (mem_inter.mp hx).2).2
      rw [eq,show ((v.n:ℤ) - x).toNat = v.n - x by omega]
      exact p
    · intro p
      obtain ⟨x,hx,eq⟩ := hl z hz d ha
      rw [eq,show ((v.n:ℤ) - x).toNat = v.n - x by omega] at p
      have hd' : -2*v.S ≤ d ∧ d ≤ 2*v.S := by
        have hd0 : |10*d| ≤ v.S := by
          rw [abs_mul,show |(10:ℤ)| = 10 by decide]
          exact h.tiny _ (mem_union_right _ (mem_union_right _ ha))
        have := abs_le.mp hd0
        omega
      have he : x ∈ arena v.n := by
        have hf : face v.n (z+d) = x := by unfold face; omega
        exact hf ▸ (faceInfo h z hz d hd').2.1
      exact ⟨x,mem_inter.mpr ⟨hx,mem_filter.mpr ⟨he,p⟩⟩,eq⟩
  unfold ii
  rw [shiftCount,filter_congr e]
  by_cases hz' : z ∈ v.U <;> by_cases hi : i = 3 <;> simp [hz',hi,full_card h.hs]

private lemma sumCount (h : Ready N m v)
    (hl : ∀ x ∈ v.Z, ∀ d ∈ allF v.s, x+d ∈ mirror v.n v.E)
    (i : Fin 4) (A : Finset ℤ) (ha : A ⊆ v.Z) :
    (∑ z ∈ A, ∑ x ∈ v.E ∩ Bset v.n, ii (full v.s i) ((v.n:ℤ)-x-z)) =
      (2:ℝ)^(k+1) * ((A.card:ℝ) - (A ∩ v.U).card * (if i = 3 then 0 else 1)) := by
  rw [sum_congr rfl (fun z hz => pointCount h hl i z (ha hz)), ← mul_sum,
    sum_sub_distrib,← sum_filter, filter_mem_eq_inter]
  simp [nsmul_eq_mul]

theorem revenue {k N m : ℕ} {v : V k} (h : Ready N m v) :
    ∃ p q : ℝ, (m:ℝ) ≤ p ∧ 5*p ≤ q ∧ (v.P.card:ℝ) ≤ 20*p ∧ m ≤ v.P.card ∧
    ∀ i : Fin 4, (∑ x ∈ v.E ∩ Bset v.n, v.panel i x) = if i=3 then q else p := by
  obtain ⟨_,_,_,_,_,hp,_,_,_,_,hl,_⟩ := street h
  obtain ⟨hu,hr,hlow,hupp,_⟩ := countBounds h
  obtain ⟨hx,hx'⟩ := countX h
  let δ := (v.L.card:ℝ) - v.R.card - 10*m
  have h₁ : (m:ℝ) ≤ δ := by
    have hh : 11*(m:ℝ) + v.R.card ≤ v.L.card := by exact_mod_cast hlow
    unfold δ
    linarith
  have h₂ : δ ≤ 2*m := by
    have hh : (v.L.card:ℝ) ≤ 12*m := by exact_mod_cast hupp
    unfold δ
    linarith [Nat.cast_nonneg (α := ℝ) v.R.card]
  refine ⟨2^(k+1)*δ,2^(k+1)*(δ+10*m),?_,?_,?_,by rw [hp]; exact hx,?_⟩
  · exact h₁.trans (le_mul_of_one_le_left ((Nat.cast_nonneg m).trans h₁)
      (one_le_pow₀ (by norm_num)))
  · rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · rw [hp]
    have hxx : (v.X.card:ℝ) ≤ 13*m*2^k := by exact_mod_cast hx'
    refine hxx.trans ?_
    rw [pow_succ]
    have he : 13*(m:ℝ) ≤ 40*δ := by linarith [Nat.cast_nonneg (α := ℝ) m]
    linarith only [mul_le_mul_of_nonneg_right he (show (0:ℝ) ≤ 2^k by positivity)]
  intro i
  simp only [V.panel,V.col,hot,mark,sig,sum_sub_distrib]
  rw [sum_comm, sumCount h hl i v.L subset_union_left, sum_comm,
    sumCount h hl i v.R subset_union_right,inter_eq_right.mpr hu,
    disjoint_iff_inter_eq_empty.mp hr.symm,h.ua,card_empty]
  unfold δ
  push_cast
  split <;> ring

end TileC
