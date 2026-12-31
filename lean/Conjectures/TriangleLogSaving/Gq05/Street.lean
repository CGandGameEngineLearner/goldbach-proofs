import Conjectures.TriangleLogSaving.Gq05.Board

-- Adapted from our GL06 Street.
-- Arena and least factor estimates adapted from our Gr05 Shape, Loss and Guarded.
open Finset Filter Real
open scoped BigOperators Classical Topology
noncomputable section
namespace VertexQ
open Crown

private lemma roughStreet {N n z : ℕ} (hn : 0 < n) (hle : n ≤ 23*N) (hz : 2 ≤ z)
    (h : clean N z) : √(log n) < log z.minFac := by
  have hp := Nat.minFac_prime (show z ≠ 1 by omega)
  have hgt : Y N < z.minFac := lt_of_not_ge fun he =>
    h z.minFac (Nat.mem_primesLE.mpr ⟨he,hp⟩) (Nat.minFac_dvd z)
  have H : exp (sqrt (log (23*N : ℝ))) < z.minFac :=
    (Nat.floor_lt (exp_pos _).le).mp hgt
  have hm : log n ≤ log (23*N : ℝ) := log_le_log (by positivity) (by exact_mod_cast hle)
  exact (sqrt_le_sqrt hm).trans_lt ((lt_log_iff_exp_lt (by exact_mod_cast hp.pos)).mpr H)

private lemma noThree {n : ℕ} (hn : 81 ≤ n) {e : ℕ} (he : e ∈ Uset n) :
    ((n:ℤ)-e) % 3 ≠ 0 := by
  obtain ⟨ha,hw⟩ := mem_filter.mp he
  have hh := (mem_filter.mp ha).2.2
  have hl : (4:ℝ) ≤ log n := by
    rw [le_log_iff_exp_le (by positivity)]
    calc
      _ = exp 1 ^ 4 := by rw [← exp_nat_mul]; norm_num
      _ ≤ (3:ℝ)^4 := pow_le_pow_left₀ (exp_pos _).le exp_one_lt_three.le _
      _ ≤ _ := by norm_num; exact_mod_cast hn
  have ht : log 3 ≤ √(log n) := by
    have hs := sqrt_le_sqrt hl
    rw [show √(4:ℝ) = 2 by norm_num] at hs
    linarith [log_three_lt_d9]
  intro h
  have hd : 3 ∣ n-e := by omega
  have hm := Nat.minFac_le_of_dvd (by decide : 2 ≤ 3) hd
  have hp : (0:ℝ) < (n-e).minFac := by exact_mod_cast Nat.minFac_pos _
  exact hw.not_ge ((log_le_log hp (by exact_mod_cast hm)).trans ht)

private lemma largeComposite {n p : ℕ} (h : 2 ≤ p) (hn : p < n) (hd : (p:ℤ) ∣ (n:ℤ)) :
    ¬ n.Prime := by
  intro hp
  exact (hp.eq_one_or_self_of_dvd p (by exact_mod_cast hd)).elim (by omega) (by omega)

private lemma streetOnly {N m : ℕ} {v : V} {U : USet} {t0 : Picks} (h : Ready N m v U t0)
    {n : ℕ} (hn : (n:ℤ) = H v + S v) :
    ∀ t : ℤ, (∀ x ∈ core v U t0, x+t ∈ mirror n
      (free n (front n (S v) (board v U t0)) (front n (-S v) (board v U t0)))) → t ∈ arms v := by
  intro t ht
  have hx (x : ℕ) (hx : x ∈ U 0) : (x:ℤ) ∈ core v U t0 :=
    mem_union_left _ (by simp [mainSet,show ∃ i, x ∈ U i from ⟨0,hx⟩])
  have hh := h.only t (by
    intro x hxu
    obtain ⟨e,he,heq⟩ := ht _ (hx x hxu)
    obtain ⟨ha,hw⟩ := mem_filter.mp (mem_sdiff.mp he).1
    have hh := (mem_filter.mp ha).2.2
    refine ⟨by omega, by omega, ?_⟩
    rw [← hn, Int.cast_natCast, show ((x:ℤ)+t).toNat = n-e by omega]
    exact hw)
  obtain ⟨x,hxU⟩ := card_pos.mp (show 0 < (U 0).card by rw [h.size]; have := h.large; omega)
  have hb : (x:ℤ) ∈ board v U t0 := mem_insert_of_mem (hx x hxU)
  obtain ⟨e,he,heq⟩ := ht _ (hx x hxU)
  have hex := (mem_sdiff.mp he).2
  simp only [rest,mem_insert] at hh
  rcases hh with rfl|rfl|h'
  · exact (hex (mem_union_left _ (mem_union_right _ (mem_image.mpr
      ⟨(x:ℤ),hb,by unfold face; omega⟩)))).elim
  · exact (hex (mem_union_right _ (mem_image.mpr ⟨(x:ℤ),hb,by unfold face; omega⟩))).elim
  · exact h'


theorem street {N m : ℕ} {v : V} {U : USet} {t0 : Picks} (h : Ready N m v U t0)
   (ha : ∀ x ∈ board v U t0, ∀ d ∈ arms v, x+d-S v ∉ board v U t0 ∧ x+d+S v ∉ board v U t0) :
   let n := spanN v
   let Z := board v U t0
   let P := front n (S v) Z
   let Q := front n (-S v) Z
   let E := free n P Q
   (∀ x ∈ Z, 1 ≤ x - S v ∧ x + S v < n) ∧
   P.card = Z.card ∧ P ⊆ Aset n ∧ P ∪ Q ⊆ Bset n ∧ Disjoint Q (Aset n) ∧
   (∃ s : ℤ, s ≠ 0 ∧ ∀ z : ℤ, (∃ p ∈ P, z = (p:ℤ)+s) ↔ ∃ q ∈ Q, z = (q:ℤ)) ∧
   (∀ x ∈ Z, ∀ d ∈ arms v, x+d ∈ mirror n E) ∧
   (∀ i, ∀ x ∈ U i, ∀ d ∈ arms v, ((x:ℤ)+d ∈ mirror n (E ∩ Bset n) ↔ d = D v i)) ∧
   (∀ x ∈ mirror n E, x % 3 ≠ 0) ∧
   ∀ t : ℤ, (∀ x ∈ core v U t0, x+t ∈ mirror n E) → t ∈ arms v := by
  intro n Z P Q E
  have hz := h.bounds
  have hs := h.ss
  have hh := h.hh
  have hg := h.big
  have hn : (n:ℤ) = H v + S v := Int.toNat_of_nonneg (by omega)
  have hc (x : ℤ) (hx : x ∈ Z) (a : ℤ) (hb : -S v ≤ a ∧ a ≤ S v) :
      (face n (x+a):ℤ) = n-(x+a) ∧ 19 < face n (x+a) ∧
      face n (x+a) ∈ arena n ∧ n-face n (x+a) = (x+a).toNat ∧ 2 ≤ (x+a).toNat := by
    have hx' := hz x hx
    simp only [face,arena,mem_filter,mem_Icc]
    omega
  have plus (x : ℤ) (hx : x ∈ Z) := hc x hx (S v) (by omega)
  have minus (x : ℤ) (hx : x ∈ Z) := hc x hx (-S v) (by omega)
  have hd (d : ℤ) (hd : d ∈ arms v) : -S v ≤ d ∧ d ≤ S v := by
    have ds := h.ds
    have : D v 0 = 0 := rfl
    rcases mem_union.mp hd with he|he <;> obtain ⟨i,_,rfl⟩ := mem_image.mp he <;>
      fin_cases i <;> simp <;> omega
  have good (x : ℤ) (hx : x ∈ Z) (d : ℤ) (hd' : d ∈ arms v) :
      face n (x+d) ∈ E := by
    obtain ⟨he,hl,har,heq,hl'⟩ := hc x hx d (hd d hd')
    obtain ⟨_,hdiv,_,_,_,hclean⟩ := h.centers x hx
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨har,?_⟩,?_⟩
    · rw [heq]
      apply roughStreet (N:=N) (by omega) (by omega) hl'
      intro p hp hv
      apply hclean d hd' p hp
      have hh' := Int.natCast_dvd_natCast.mpr hv
      rwa [Int.toNat_of_nonneg (by omega : 0 ≤ x+d)] at hh'
    · intro hm
      rcases mem_union.mp hm with h₁|h₁
      · rcases mem_union.mp h₁ with h₂|h₂
        · have hpr := (mem_filter.mp h₂).2
          specialize hdiv d hd'
          rw [← hn, ← he] at hdiv
          rcases hdiv with h₃|h₃
          · exact largeComposite (by decide : 2 ≤ 11) (by omega) h₃ hpr
          · exact largeComposite (by decide : 2 ≤ 19) (by omega) h₃ hpr
        · obtain ⟨y,hy,hy'⟩ := mem_image.mp h₂
          have := (plus y hy).1
          exact (ha x hx d hd').1 (by rw [show x+d-S v = y by omega]; exact hy)
      · obtain ⟨y,hy,hy'⟩ := mem_image.mp h₁
        have := (minus y hy).1
        exact (ha x hx d hd').2 (by rw [show x+d+S v = y by omega]; exact hy)
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,streetOnly h hn⟩
  · intro x hx
    have := hz x hx
    omega
  · apply card_image_of_injOn
    intro x hx y hy he
    change face n (x+S v) = face n (y+S v) at he
    have hx' := (plus x hx).1
    have hy' := (plus y hy).1
    omega
  · intro p hp
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    refine mem_filter.mpr ⟨(plus x hx).2.2.1,?_⟩
    rw [face,hn,show H v + S v - (x+S v) = H v - x by ring]
    exact (h.centers x hx).2.2.1
  · intro p hp
    rcases mem_union.mp hp with hp|hp <;> obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    · refine mem_filter.mpr ⟨(plus x hx).2.2.1,?_⟩
      rw [(plus x hx).2.2.2.1]
      exact (h.centers x hx).2.2.2.1
    · refine mem_filter.mpr ⟨(minus x hx).2.2.1,?_⟩
      rw [(minus x hx).2.2.2.1,← sub_eq_add_neg]
      exact (h.centers x hx).2.2.2.2.1
  · apply disjoint_left.mpr
    intro q hq hq'
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hq
    obtain ⟨he,hl,_⟩ := minus x hx
    apply largeComposite (by decide : 2 ≤ 5) (by omega) _ (mem_filter.mp hq').2
    rw [he,hn,show H v + S v - (x + -S v) = H v + 2*S v - x by ring]
    exact (h.centers x hx).1
  · refine ⟨2*S v,by omega,fun z => ⟨?_,?_⟩⟩
    · rintro ⟨p,hp,rfl⟩
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
      refine ⟨_,mem_image_of_mem _ hx,?_⟩
      rw [(plus x hx).1,(minus x hx).1]
      ring
    · rintro ⟨q,hq,rfl⟩
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hq
      refine ⟨_,mem_image_of_mem _ hx,?_⟩
      rw [(minus x hx).1,(plus x hx).1]
      ring
  · intro x hx d hd'
    exact ⟨_,good x hx d hd',by rw [(hc x hx d (hd d hd')).1]; ring⟩
  · intro i x hx d hd'
    have hb : (x:ℤ) ∈ Z := mem_insert_of_mem (mem_union_left _
      (mem_image_of_mem _ (mem_biUnion.mpr ⟨i,mem_univ _,hx⟩)))
    obtain ⟨he,_,har,heq,_⟩ := hc x hb d (hd d hd')
    rw [← h.hits i x hx d hd']
    constructor
    · rintro ⟨e,he',h⟩
      have hi : e = face n (x+d) := by omega
      rw [hi] at he'
      exact heq ▸ (mem_filter.mp (mem_inter.mp he').2).2
    · intro hp
      exact ⟨_,mem_inter.mpr ⟨good x hb d hd',mem_filter.mpr ⟨har,heq.symm ▸ hp⟩⟩,
        by rw [he]; ring⟩
  · rintro x ⟨e,he,rfl⟩
    exact noThree (by omega) (mem_sdiff.mp he).1

end VertexQ
