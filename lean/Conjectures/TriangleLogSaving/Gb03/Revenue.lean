import Conjectures.TriangleLogSaving.Gb03.Scatter

-- Adapted from our GQ03 with original credits.
-- Adapted from our GQ10 with original credits.
-- Adapted from our GQ05 with original credits.
-- Adapted from our private GL06 Values and Revenue, using the GR05 arena.
open Finset Filter Real
open scoped BigOperators Classical Topology
noncomputable section
namespace TideB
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

variable {N m : ℕ} {v : V} {U : USet} {t : Picks}

private def bonus (v : V) (t : Picks) := insert (t 0:ℤ) (auxSet v t)
private def piece (v : V) (t : Picks) (i : Fin 5) :=
  (offs (Fin.natAdd 4 i)).image fun j => (t i:ℤ)+j*R v

private lemma pieces (v : V) (t : Picks) :
    bonus v t = univ.biUnion (piece v t) := by
  have e : univ = insert (0:Fin 5) (univ.erase (0:Fin 5)) := (insert_erase (mem_univ _)).symm
  conv_rhs => rw [e,biUnion_insert]
  have a : piece v t 0 = {(t 0:ℤ)} := by
    change ({0} : Finset ℤ).image (fun j => (t 0:ℤ)+j*R v) = _
    simp
  rw [a,singleton_union]
  rfl

private lemma paid (h : Ready N m v U t) :
    (bonus v t).card = 12 ∧ Disjoint (mainSet U) (bonus v t) := by
  have key (j : ℤ) (hj : j ∈ extra) : j*R v ∈ keys v := by
    have h0 : (0:ℤ) ∈ rest v := mem_union_left _ (mem_union_left _
      (mem_image.mpr ⟨0,mem_univ _,rfl⟩))
    exact mem_biUnion.mpr ⟨j,hj,mem_image.mpr ⟨0,h0,add_zero _⟩⟩
  have sub (i : Fin 5) : offs (Fin.natAdd 4 i) ⊆ extra := by fin_cases i <;> decide
  have pick (i : Fin 5) : t i ∈ univ.biUnion U ∪ univ.image t :=
    mem_union_right _ (mem_image_of_mem _ (mem_univ i))
  rw [pieces]
  constructor
  · have dis : ∀ i j, i ≠ j → Disjoint (piece v t i) (piece v t j) := by
      intro i j hij
      apply disjoint_left.mpr
      intro x hx hy
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
      obtain ⟨b,hb,he⟩ := mem_image.mp hy
      exact hij (h.inj (h.separate _ (pick i) _ (pick j) _ (key a (sub i ha))
        _ (key b (sub j hb)) he.symm))
    rw [card_biUnion (fun i _ j _ => dis i j)]
    have eq (i : Fin 5) : (piece v t i).card = (offs (Fin.natAdd 4 i)).card :=
      card_image_of_injective _ (fun _ _ e => mul_right_cancel₀ h.ds.ne' (add_left_cancel e))
    simp_rw [eq]
    decide
  · apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hy
    obtain ⟨b,hb,he⟩ := mem_image.mp hi
    have eq := h.separate a (mem_union_left _ ha) _ (pick i) _ (key 0 (by decide))
      _ (key b (sub i hb)) (by simpa using he.symm)
    exact disjoint_left.mp h.dis ha (mem_image.mpr ⟨i,mem_univ _,eq.symm⟩)

private lemma splitBoard (v : V) (U : USet) (t : Picks) :
    board v U t = mainSet U ∪ bonus v t := by
  ext x
  simp only [board,core,bonus,mem_insert,mem_union]
  tauto

theorem size {N m : ℕ} {v : V} {U : USet} {t : Picks} (h : Ready N m v U t) :
    (board v U t).card = 9*m+24 ∧ (wide v (board v U t)).card = 2*(board v U t).card ∧
    2 ≤ (core v U t).card := by
  have hmain : (mainSet U).card = 9*m+12 := by
    unfold mainSet
    rw [card_image_of_injective _ (Nat.cast_injective (R:=ℤ)),
      card_biUnion (fun i _ j _ hij => h.apart i j hij)]
    simp [h.size,Fin.sum_univ_succ,amount]
    omega
  refine ⟨?_,?_,?_⟩
  · rw [splitBoard,card_union_of_disjoint (paid h).2,hmain,(paid h).1]
  · let Z := board v U t
    have hw := (scatter h.toDry).2.1
    have dis : ∀ x ∈ Z, ∀ y ∈ Z, x ≠ y →
        Disjoint ((wings v).image fun b => x+b) ((wings v).image fun b => y+b) := by
      intro x hx y hy ne
      apply disjoint_left.mpr
      intro z hz hk
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hz
      obtain ⟨a,ha,eq⟩ := mem_image.mp hk
      exact ne (hw x hx b hb y hy a ha eq.symm).1
    have wc : (wings v).card = 2 := by
      have := h.ds
      unfold wings B
      rw [card_insert_of_notMem (by simp only [mem_singleton]; omega),card_singleton]
    unfold wide
    rw [card_biUnion dis]
    simp only [card_image_of_injective _ (add_right_injective _), wc, sum_const, smul_eq_mul,mul_comm,Z]
  · exact le_trans (by rw [hmain]; omega : 2 ≤ (mainSet U).card)
      (card_le_card subset_union_left)

private def payout (m : ℕ) (j : ℤ) : ℝ :=
    (∑ i : Fin 4, if j ∈ gain i then (amount m i:ℝ) else 0) + 12

private lemma yieldAt (h : Ready N m v U t) {E : Finset ℕ}
    (hl : ∀ x ∈ board v U t, ∀ d ∈ arms v, x+d ∈ mirror (spanN v) E)
    (he : E ⊆ (Icc 1 (spanN v)).filter fun x => spanN v ≤ 4*x ∧ 2*x < spanN v)
    (j : ℤ) (hd : j*R v ∈ arms v) :
    (∑ x ∈ E ∩ Bset (spanN v), if (spanN v:ℤ)-x-j*R v ∈ board v U t then (1:ℝ) else 0) =
      payout m j := by
  let d := j*R v
  let f (z : ℤ) : ℝ := if (z+d).toNat.Prime then 1 else 0
  have e (z : ℤ) (hz : z ∈ board v U t) :
      z+d ∈ mirror (spanN v) (E ∩ Bset (spanN v)) ↔ (z+d).toNat.Prime := by
    constructor
    · rintro ⟨x,hx,eq⟩
      have p := (mem_filter.mp (mem_inter.mp hx).2).2
      rw [eq,show ((spanN v:ℤ) - x).toNat = spanN v - x by omega]
      exact p
    · intro p
      obtain ⟨x,hx,eq⟩ := hl z hz d hd
      rw [eq,show ((spanN v:ℤ) - x).toNat = spanN v - x by omega] at p
      exact ⟨x,mem_inter.mpr ⟨hx,mem_filter.mpr ⟨he hx,p⟩⟩,eq⟩
  have eq : ∀ i : Fin 4, ∑ x ∈ U i, f x = if j ∈ gain i then (amount m i:ℝ) else 0 := by
    intro i
    have ex : ∀ x ∈ U i, f x = if j ∈ gain i then (1:ℝ) else 0 := by
      intro x hx
      have ex' : ((x:ℤ)+d).toNat.Prime ↔ j ∈ gain i := by
        rw [h.main i x hx d hd]
        exact ⟨fun ⟨k,hk,ee⟩ => (mul_right_cancel₀ h.ds.ne' ee : j = k).symm ▸ hk,
          fun hj => ⟨j,hj,rfl⟩⟩
      simp only [f,ex']
    rw [sum_congr rfl ex,sum_const,nsmul_eq_mul,h.size]
    split <;> simp
  have ez : ∑ z ∈ bonus v t, f z = 12 := by
    rw [sum_congr rfl (show ∀ z ∈ bonus v t, f z = 1 from
      fun z hz => ite_eq_left (h.more z hz d hd)),sum_const,nsmul_eq_mul,(paid h).1]
    norm_num
  rw [shiftCount]
  have hh : ((board v U t).filter fun y => y+d ∈ mirror (spanN v) (E ∩ Bset (spanN v))).card =
      ((board v U t).filter fun y => (y+d).toNat.Prime).card :=
    congrArg Finset.card (filter_congr e)
  rw [hh]
  have hc : (∑ z ∈ board v U t, f z) =
      (((board v U t).filter fun y => (y+d).toNat.Prime).card:ℝ) := by
    simp only [f,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rw [← hc,splitBoard, sum_union (paid h).2,ez,mainSet,
    sum_image (Nat.cast_injective (R:=ℤ)).injOn,sum_biUnion (fun i _ k _ hik => h.apart i k hik)]
  exact congrArg (· + 12) (sum_congr rfl fun i _ => eq i)

private def numD : Fin 5 → ℤ := ![0,1,10,1000,1200]

private lemma payoutTotal (m : ℕ) (i : Fin 5) :
    (if i = 0 then payout m 0 else payout m (numD i) + payout m (-numD i)) =
      ![(m:ℝ)+24,m+24,m+24,9*m+36,6*m+24] i := by
  fin_cases i <;> norm_num [payout,numD,Fin.sum_univ_succ,gain,amount] <;> ring

theorem revenue {N m : ℕ} {v : V} {U : USet} {t : Picks} (h : Ready N m v U t) {E : Finset ℕ}
   (hl : ∀ x ∈ board v U t, ∀ d ∈ arms v, x+d ∈ mirror (spanN v) E)
   (he : E ⊆ (Icc 1 (spanN v)).filter fun x => spanN v ≤ 4*x ∧ 2*x < spanN v) :
   let g := panel (spanN v) v (board v U t)
   ∀ i : Fin 5, (∑ x ∈ E ∩ Bset (spanN v), g i x) =
      ![(m:ℝ)+24,m+24,m+24,9*m+36,6*m+24] i := by
  intro g i
  rw [← payoutTotal]
  have e : numD i * R v = D v i := by fin_cases i <;> simp [numD,D]
  have hp := yieldAt h hl he (numD i) (by
    rw [e]; exact mem_union_left _ (mem_image_of_mem _ (mem_univ i)))
  by_cases hi : i = 0
  · subst i
    simpa [g,panel,mark,numD] using hp
  have hn := yieldAt h hl he (-numD i) (by
    rw [neg_mul,e]; exact mem_union_right _ (mem_image_of_mem (fun j => -D v j) (mem_univ i)))
  rw [e] at hp
  simp only [neg_mul,e,sub_neg_eq_add] at hn
  simp only [g,panel,mark,hi,↓reduceIte,col,sum_add_distrib,hp,hn]

end TideB
