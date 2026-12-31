import Conjectures.TriangleLogSaving.Gv06.TransferRow

open Finset
open scoped Classical
noncomputable section
namespace PairG

private def col (n : ℕ) (E : Finset Row) (i : Fin 4) := E.image fun e => spot n e i

private lemma info {N b m Q n : ℕ} {E : Finset Row} (h : Frame N b m Q)
    (hl : 1199*b ≤ n) (hE : Batch N b m Q n E) (e : Row) (he : e ∈ E) :
    spot n e 0 + e.d = spot n e 2 ∧ spot n e 3 + e.d = spot n e 1 ∧
    spot n e 0 % Q = spot n e 3 % Q ∧ 2*m ∣ e.d ∧
    e.u ≤ n ∧ e.y ≤ n ∧ 850*b ≤ e.y ∧ e.y-e.d < 685*b ∧
    685*b ≤ e.u-e.d ∧ e.u-e.d < 686*b := by
  obtain ⟨⟨hd,hd',hdm⟩,hu,hu',hy,hy',hq,_⟩ := hE.1.1 e he
  have := h.bn
  change n-e.u+e.d = n-(e.u-e.d) ∧ n-e.y+e.d = n-(e.y-e.d) ∧
    (n-e.u) % Q = (n-e.y) % Q ∧ _
  refine ⟨by omega, by omega, ?_, hdm, by omega, by omega, hy, by omega, hu, hu'⟩
  apply Nat.ModEq.add_right_cancel (show Nat.ModEq Q e.u e.y from hq)
  rw [Nat.sub_add_cancel (by omega : e.u ≤ n), Nat.sub_add_cancel (by omega : e.y ≤ n)]

private lemma inject {N b m Q n : ℕ} {E : Finset Row} (h : Frame N b m Q)
    (hl : 1199*b ≤ n) (hE : Batch N b m Q n E)
    (ha : ∀ e ∈ E, spot n e 0 ∈ A n) (i : Fin 4) :
    Set.InjOn (fun e => spot n e i) (E : Set Row) := by
  intro e he f hf hef
  obtain ⟨xe,_,_,de,ue,ye,_⟩ := info h hl hE e he
  obtain ⟨xf,_,_,df,uf,yf,_⟩ := info h hl hE f hf
  fin_cases i
  · change n-e.u = n-f.u at hef
    exact hE.1.2.1 he hf (by omega)
  · change n-(e.y-e.d) = n-(f.y-f.d) at hef
    apply hE.2.2.2 he hf
    change e.y-e.d = f.y-f.d
    omega
  · change spot n e 2 = spot n f 2 at hef
    have hd := Nat.ModEq.trans de.modEq_zero_nat df.zero_modEq_nat
    have hm := Nat.ModEq.add_right_cancel hd
      (show Nat.ModEq (2*m) (spot n e 0 + e.d) (spot n f 0 + f.d) by rw [xe,xf,hef])
    have hh := (hE.2.1 f hf).2.1 _ (ha e he) (hm.of_dvd (dvd_mul_left m 2))
    change n-e.u = n-f.u at hh
    exact hE.1.2.1 he hf (by omega)
  · change n-e.y = n-f.y at hef
    exact hE.2.2.1 he hf (by omega)

private lemma sepCol {N b m Q n : ℕ} {E : Finset Row} (h : Frame N b m Q)
    (hl : 1199*b ≤ n) (hE : Batch N b m Q n E) :
    Disjoint (col n E 2) (col n E 3) := by
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨e,he,rfl⟩ := mem_image.mp hx
  obtain ⟨f,hf,eq⟩ := mem_image.mp hy
  obtain ⟨_,_,_,_,ue,_,_,_,_,he'⟩ := info h hl hE e he
  obtain ⟨_,_,_,_,_,yf,hf',_⟩ := info h hl hE f hf
  change n-f.y = n-(e.u-e.d) at eq
  omega

private lemma filtered (S : Finset ℕ) (q r : ℕ) :
    (S.filter (fun x => x % q = r)).card =
      ∑ x ∈ S, if x % q = r then 1 else 0 := by
  rw [← sum_filter]
  simp

private lemma conserve {N b m Q n : ℕ} {E : Finset Row} (h : Frame N b m Q)
    (hl : 1199*b ≤ n) (hE : Batch N b m Q n E)
    (ha : ∀ e ∈ E, spot n e 0 ∈ A n)
    (hd : Disjoint (col n E 0) (col n E 1))
    (f : ℕ → ℕ)
    (hf : ∀ e ∈ E, f (spot n e 0) + f (spot n e 1) =
      f (spot n e 2) + f (spot n e 3)) :
    ∑ x ∈ col n E 0 ∪ col n E 1, f x = ∑ x ∈ col n E 2 ∪ col n E 3, f x := by
  rw [sum_union hd, sum_union (sepCol h hl hE)]
  have hi := inject h hl hE ha
  unfold col
  rw [sum_image (hi 0), sum_image (hi 1), sum_image (hi 2), sum_image (hi 3),
    ← sum_add_distrib, ← sum_add_distrib]
  exact sum_congr rfl hf

private lemma preserved {n m : ℕ} {C : Finset ℕ}
    (same : ∀ a ∈ A n, ∀ j : ℤ, Odd j ∨ (j ≠ 0 ∧ 8*j.natAbs*m ≤ n) →
      ∀ x : ℕ, (x:ℤ)-a = j*m → (x ∈ B n ↔ x ∈ C))
    (h0 : 0 ∉ C) :
    ∀ x ∈ A n, (x+m ∈ B n ↔ x+m ∈ C) ∧ (x-m ∈ B n ↔ x-m ∈ C) := by
  intro x hx
  refine ⟨same x hx 1 (.inl (by decide)) _ (by omega), ?_⟩
  by_cases h : m ≤ x
  · exact same x hx (-1) (.inl (by decide)) _ (by omega)
  · have hn : 0 ∉ B n := fun hh => by
      have := (mem_Icc.mp (mem_filter.mp (mem_filter.mp hh).1).1).1
      omega
    simp [Nat.sub_eq_zero_of_le (by omega : x ≤ m), hn, h0]

theorem transfer {N b m Q n : ℕ} {E : Finset Row} (h : Frame N b m Q)
    (hl : 1199*b ≤ n) (hh : n ≤ 1203*b) (hE : Batch N b m Q n E) :
let I := (Finset.Icc 1 n).filter fun x => n ≤ 4*x ∧ 2*x < n
let A := I.filter Nat.Prime
let B := I.filter fun x => (n-x).Prime
let m := (Finset.range (n+1)).sup fun j : ℕ =>
   if (2:ℝ)^j ≤ (n:ℝ)/(8*Real.sqrt (Real.log n)) then (2:ℕ)^j else 0
let hist := fun (S T : Finset ℕ) => ∀ i ∈ Finset.range (2*m),
   (S.filter fun x => x % (2*m)=i).card = (T.filter fun x => x % (2*m)=i).card
let good := fun (l : ℝ) (C : Finset ℕ) =>
   C ⊆ I ∧ ∀ x ∈ C, l < Real.log (n-x).minFac
let count := fun (X S : Finset ℕ) (d : ℤ) =>
    ((X ×ˢ S).filter fun p => (p.2:ℤ)-(p.1:ℤ)=d).card
let agree := fun (X S T : Finset ℕ) =>
   ∀ j : ℤ, Odd j ∨ (j ≠ 0 ∧ 8*j.natAbs*m ≤ n) →
     count X S (j*m) = count X T (j*m)
let admissible := fun (C : Finset ℕ) =>
  good (Real.sqrt (Real.log n)) C ∧ hist B C ∧ agree A B C ∧
  (∀ x ∈ A, (x+m ∈ B ↔ x+m ∈ C) ∧ (x-m ∈ B ↔ x-m ∈ C))
∃ C : Finset ℕ, admissible C ∧
  ((A ∩ B).card : ℝ)+ (E.card:ℝ) ≤ ((A ∩ C).card : ℝ) ∧
  (∑ x ∈ B, x) = ∑ x ∈ C, x ∧
  (C \ B).card + (B \ C).card + 4*(A ∩ B).card = 4*(A ∩ C).card ∧
  (∀ q ∈ Finset.Icc 1 n, (q:ℝ) ≤ Real.log (Real.log n) → ∀ r ∈ Finset.range q,
    (B.filter fun x => x % q=r).card = (C.filter fun x => x % q=r).card) := by
  have ro := rowOK h hl hh hE
  have ha : ∀ e ∈ E, spot n e 0 ∈ A n := fun e he => ((ro e he).2.2.1 0).mpr rfl
  have atA (i : Fin 4) (x : ℕ) (hx : x ∈ col n E i) : x ∈ A n ↔ i = 0 := by
    obtain ⟨e,he,rfl⟩ := mem_image.mp hx
    exact (ro e he).2.2.1 i
  have atB (i : Fin 4) (x : ℕ) (hx : x ∈ col n E i) : x ∈ B n ↔ 2 ≤ i.val := by
    obtain ⟨e,he,rfl⟩ := mem_image.mp hx
    exact (ro e he).2.1 i
  let P := col n E 0 ∪ col n E 1
  let R := col n E 2 ∪ col n E 3
  let C := (B n \ R) ∪ P
  have hd : Disjoint (col n E 0) (col n E 1) :=
    disjoint_left.mpr fun x hx hy => by
      have := (atA 1 x hy).mp ((atA 0 x hx).mpr rfl)
      contradiction
  have hp : Disjoint (B n) P := by
    apply disjoint_left.mpr
    intro x hx hy
    rcases mem_union.mp hy with h0|h1
    · exact (by decide : ¬ 2 ≤ (0:Fin 4).val) ((atB 0 x h0).mp hx)
    · exact (by decide : ¬ 2 ≤ (1:Fin 4).val) ((atB 1 x h1).mp hx)
  have hr : R ⊆ B n := by
    intro x hx
    rcases mem_union.mp hx with h2|h3
    · exact (atB 2 x h2).mpr (by decide)
    · exact (atB 3 x h3).mpr (by decide)
  have gok (x : ℕ) (hx : x ∈ C) : okay n x := by
    rcases mem_union.mp hx with hb|hy
    · exact oldOK h hl hh x (mem_sdiff.mp hb).1
    rcases mem_union.mp hy with h0|h1
    · obtain ⟨e,he,rfl⟩ := mem_image.mp h0
      exact (ro e he).1 0
    · obtain ⟨e,he,rfl⟩ := mem_image.mp h1
      exact (ro e he).1 1
  have changeSum (f : ℕ → ℕ)
      (hf : ∀ e ∈ E, f (spot n e 0) + f (spot n e 1) =
        f (spot n e 2) + f (spot n e 3)) :
      ∑ x ∈ B n, f x = ∑ x ∈ C, f x := by
    have aux : ∑ x ∈ P, f x = ∑ x ∈ R, f x := conserve h hl hE ha hd f hf
    unfold C
    rw [sum_union (hp.mono_left sdiff_subset), aux, sum_sdiff hr]
  have same : ∀ a ∈ A n, ∀ j : ℤ, Odd j ∨ (j ≠ 0 ∧ 8*j.natAbs*m ≤ n) →
      ∀ x : ℕ, (x:ℤ)-a = j*m → (x ∈ B n ↔ x ∈ C) := by
    intro a ha' j hj x hx
    have out (i : Fin 4) : x ∉ col n E i := by
      intro hxi
      obtain ⟨e,he,rfl⟩ := mem_image.mp hxi
      exact (ro e he).2.2.2 i a ha' j hj hx
    simp [C, R, P, out]
  have cour : A n ∩ C = (A n ∩ B n) ∪ col n E 0 := by
    ext x
    have h0 := atA 0 x
    have h1 := atA 1 x
    have h2 := atA 2 x
    have h3 := atA 3 x
    simp only [C, P, R, mem_inter, mem_union, mem_sdiff]
    simp at h0 h1 h2 h3
    tauto
  have size (i : Fin 4) : (col n E i).card = E.card :=
    card_image_of_injOn (inject h hl hE ha i)
  have gain : (A n ∩ C).card = (A n ∩ B n).card + E.card := by
    rw [cour, card_union_of_disjoint (hp.mono inter_subset_right subset_union_left), size]
  have addEq : C \ B n = P := by
    ext x
    have hnot : x ∈ B n → x ∉ P := fun hb => disjoint_left.mp hp hb
    simp only [C, mem_sdiff, mem_union]
    tauto
  have subEq : B n \ C = R := by
    ext x
    have hnot : x ∈ B n → x ∉ P := fun hb => disjoint_left.mp hp hb
    have hr' : x ∈ R → x ∈ B n := fun hx => hr hx
    simp only [C, mem_sdiff, mem_union]
    tauto
  have mt := h.top n hl hh
  unfold mD at mt
  dsimp only
  rw [mt]
  refine ⟨C, ⟨⟨fun x hx => (gok x hx).1, fun x hx => (gok x hx).2⟩, ?_, ?_,
    preserved same (fun hx => ?_)⟩, ?_, ?_, ?_, ?_⟩
  · intro i _
    rw [filtered, filtered]
    apply changeSum
    intro e he
    obtain ⟨hu,hy,_,hdm,_⟩ := info h hl hE e he
    have ha2 := hdm.modEq_zero_nat.add_left (spot n e 0)
    have ha1 := hdm.modEq_zero_nat.add_left (spot n e 3)
    rw [hu, add_zero] at ha2
    rw [hy, add_zero] at ha1
    rw [ha2, ha1]
  · intro j hj
    congr 1
    ext ⟨a,x⟩
    rw [mem_filter, mem_filter, mem_product, mem_product]
    exact and_congr_left fun he => and_congr_right fun hx => same a hx j hj x he
  · have := (mem_Icc.mp (mem_filter.mp (gok 0 hx).1).1).1
    omega
  · exact_mod_cast gain.ge
  · apply changeSum (fun x => x)
    intro e he
    obtain ⟨hu,hy,_⟩ := info h hl hE e he
    omega
  · change (C \ B n).card + (B n \ C).card + 4*(A n ∩ B n).card = 4*(A n ∩ C).card
    rw [addEq, subEq, gain]
    unfold P R
    rw [card_union_of_disjoint hd, card_union_of_disjoint (sepCol h hl hE), size, size, size, size]
    omega
  · intro q hq hlog r _
    have hnn : n ≤ N := by have := h.lo; omega
    have hn : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n by have := h.bn; omega)
    have hqQ := h.all q (mem_Icc.mp hq).1 (hlog.trans (Real.log_le_log
      (Real.log_pos hn) (Real.log_le_log (by linarith) (Nat.cast_le.mpr hnn))))
    rw [filtered, filtered]
    apply changeSum
    intro e he
    obtain ⟨hu,hy,heq,_⟩ := info h hl hE e he
    have h03 := (show Nat.ModEq Q (spot n e 0) (spot n e 3) from heq).of_dvd hqQ
    have h21 := h03.add_right e.d
    rw [hu,hy] at h21
    rw [h03,h21, add_comm]
end PairG
