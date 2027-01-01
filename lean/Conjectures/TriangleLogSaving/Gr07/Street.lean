import Conjectures.TriangleLogSaving.Gr07.Board

-- Adapted from our GB04 with original credits.
-- Adapted from our GB03 with original credits.
-- Adapted from our GQ03 with original credits.
-- Adapted from our GQ10 Street.

-- Adapted from our GQ05 Street, based on our GL06 Street.
-- Arena and least factor estimates adapted from our Gr05 Shape, Loss and Guarded.
open Finset Filter Real
open scoped BigOperators Classical Topology
noncomputable section
namespace OrbitH
open Crown

private lemma noFive {n : ℕ} (hn : 81 ≤ n) {e : ℕ} (he : e ∈ Uset n) :
    ((n:ℤ)-e) % 5 ≠ 0 := by
  obtain ⟨ha,hw⟩ := mem_filter.mp he
  have hh := (mem_filter.mp ha).2.2
  have hl : (4:ℝ) ≤ log n := by
    rw [le_log_iff_exp_le (by positivity)]
    calc
      _ = exp 1 ^ 4 := by rw [← exp_nat_mul]; norm_num
      _ ≤ (3:ℝ)^4 := pow_le_pow_left₀ (exp_pos _).le exp_one_lt_three.le _
      _ ≤ _ := by norm_num; exact_mod_cast hn
  have ht : log 5 ≤ √(log n) := by
    have hs := sqrt_le_sqrt hl
    rw [show √(4:ℝ) = 2 by norm_num] at hs
    refine le_trans ?_ hs
    rw [log_le_iff_le_exp (by norm_num)]
    rw [show (2 : ℝ) = 1+1 by norm_num, exp_add]
    nlinarith [exp_one_gt_d9]
  intro h
  have hd : 5 ∣ n-e := by omega
  have hm := Nat.minFac_le_of_dvd (by decide : 2 ≤ 5) hd
  have hp : (0:ℝ) < (n-e).minFac := by exact_mod_cast Nat.minFac_pos _
  exact hw.not_ge ((log_le_log hp (by exact_mod_cast hm)).trans ht)

private lemma streetOnly {N m : ℕ} {v : V} {U : USet} {t0 : Picks} (h : Ready N m v U t0)
    {n : ℕ} (hn : (n:ℤ) = H v + S v) :
    ∀ t : ℤ, (∀ x ∈ core v U t0, x+t ∈ mirror n
      (free n (front n (S v) (wide v (board v U t0))) (front n (-S v) (wide v (board v U t0))))) → t ∈ arms v := by
  intro t ht
  have hx (x : ℕ) (hx : x ∈ U 0) : (x:ℤ) ∈ core v U t0 :=
    mem_union_left _ (by simp [mainSet,show ∃ i, x ∈ U i from ⟨0,hx⟩])
  have hh := h.only t (by
    intro x hxu
    obtain ⟨e,he,heq⟩ := ht _ (hx x hxu)
    obtain ⟨ha,hw⟩ := mem_filter.mp (mem_sdiff.mp he).1
    have hh := (mem_filter.mp ha).2.2
    refine ⟨by omega, by omega, ?_⟩
    rw [← hn, Int.toNat_natCast, show ((x:ℤ)+t).toNat = n-e by omega]
    exact hw)
  obtain ⟨x,hxU⟩ := card_pos.mp (show 0 < (U 0).card by rw [h.size]; simp [amount];have := h.large;omega)
  have hb : (x:ℤ) ∈ board v U t0 := mem_insert_of_mem (hx x hxU)
  obtain ⟨e,he,heq⟩ := ht _ (hx x hxU)
  have hex := (mem_sdiff.mp he).2
  rcases mem_union.mp hh with hmem|hmem
  · exact hmem
  have both (b : ℤ) (hb' : b ∈ wings v) : t ≠ S v+b ∧ t ≠ -S v+b := by
    have hwide : (x:ℤ)+b ∈ wide v (board v U t0) :=
      mem_biUnion.mpr ⟨_,hb,mem_image_of_mem _ hb'⟩
    constructor
    · intro ht'
      exact hex (mem_union_left _ (mem_union_right _ (mem_image.mpr
        ⟨_,hwide,by unfold face; omega⟩)))
    · intro ht'
      exact hex (mem_union_right _ (mem_image.mpr ⟨_,hwide,by unfold face; omega⟩))
  have h1 := both (B v) (by simp [wings])
  have h2 := both (-B v) (by simp [wings])
  simp only [ports,mem_insert,mem_singleton] at hmem
  omega

private lemma portWing {v : V} {b : ℤ} (hb : b ∈ wings v) :
    b + S v ∈ ports v ∧ b + -S v ∈ ports v := by
  simp only [ports,wings,mem_insert,mem_singleton] at *
  omega

theorem street {N m : ℕ} {v : V} {U : USet} {t : Picks} (h : Ready N m v U t)
   (ha : ∀ x ∈ board v U t, ∀ d ∈ arms v, ∀ z ∈ board v U t, ∀ b ∈ ports v, x+d ≠ z+b) :
   let Z := board v U t
   let n := spanN v
   let X := wide v Z
   let P := front n (S v) X
   let Q := front n (-S v) X
   let E := free n P Q
   (∀ x ∈ X, 1 ≤ x - S v ∧ x + S v < n) ∧
   P.card = X.card ∧ P ⊆ Aset n ∧ P ∪ Q ⊆ Bset n ∧ Disjoint Q (Aset n) ∧
   (∃ s : ℤ, s ≠ 0 ∧ ∀ z : ℤ, (∃ p ∈ P, z = (p:ℤ)+s) ↔ ∃ q ∈ Q, z = (q:ℤ)) ∧
   (∀ x ∈ Z, ∀ d ∈ arms v, x+d ∈ mirror n E) ∧
   (∀ x ∈ mirror n E, x % 5 ≠ 0) ∧
   ∀ r : ℤ, (∀ x ∈ core v U t, x+r ∈ mirror n E) → r ∈ arms v := by
  intro Z n X P Q E
  have hz (x) (hx : x ∈ Z) := (h.centers x hx).1
  have hs := h.ss
  have hh := h.hh
  have hg := h.big
  have hn : (n:ℤ) = H v + S v := Int.toNat_of_nonneg (by omega)
  have wx (y : ℤ) (hy : y ∈ X) : ∃ x ∈ Z, ∃ b ∈ wings v, x+b=y := by
    simpa only [X,wide,mem_biUnion,mem_image] using hy
  have rs : R v ≤ (v.k:ℤ)*R v := le_mul_of_one_le_left h.ds.le (by have := h.kp; omega)
  have small (b : ℤ) (hb : b ∈ wings v) : -S v ≤ b ∧ b ≤ S v := by
    have := h.ds
    simp only [wings,mem_insert,mem_singleton,B,S] at hb ⊢
    omega
  have hc (x : ℤ) (hx : x ∈ Z) (a : ℤ) (hb : -2*S v ≤ a ∧ a ≤ 2*S v) :
      (face n (x+a):ℤ) = n-(x+a) ∧ face n (x+a) ∈ arena n ∧
      n-face n (x+a) = (x+a).toNat := by
    have hx' := hz x hx
    simp only [face,arena,mem_filter,mem_Icc]
    omega
  have side (y : ℤ) (hy : y ∈ X) (a : ℤ) (hab : -S v ≤ a ∧ a ≤ S v) :
      (face n (y+a):ℤ) = n-(y+a) ∧ face n (y+a) ∈ arena n ∧
      n-face n (y+a) = (y+a).toNat := by
    obtain ⟨x,hx,b,hb,rfl⟩ := wx y hy
    rw [add_assoc]
    exact hc x hx _ (by have := small b hb; omega)
  have plus (x : ℤ) (hx : x ∈ X) := side x hx (S v) (by omega)
  have minus (x : ℤ) (hx : x ∈ X) := side x hx (-S v) (by omega)
  have hd (d : ℤ) (hd : d ∈ arms v) : -2*S v ≤ d ∧ d ≤ 2*S v := by
    have hds := h.ds
    rcases mem_union.mp hd with he|he <;> obtain ⟨i,_,rfl⟩ := mem_image.mp he <;>
      fin_cases i <;> norm_num [D,S,ds,add_mul,mul_assoc] <;> omega
  have good (x : ℤ) (hx : x ∈ Z) (d : ℤ) (hd' : d ∈ arms v) :
      face n (x+d) ∈ E := by
    obtain ⟨he,har,heq⟩ := hc x hx d (hd d hd')
    obtain ⟨hdiv,hclean⟩ := (h.centers x hx).2.2.2 d hd'
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨har,?_⟩,?_⟩
    · rw [heq]
      exact hclean
    · intro hm
      rcases mem_union.mp hm with h₁|h₁
      · rcases mem_union.mp h₁ with h₂|h₂
        · have hpr := (mem_filter.mp h₂).2
          rw [face,hn] at hpr
          exact hdiv hpr
        · obtain ⟨y,hy,hy'⟩ := mem_image.mp h₂
          have := (plus y hy).1
          obtain ⟨z,hz,b,hb,hyb⟩ := wx y hy
          exact ha x hx d hd' z hz _ (portWing hb).1 (by omega)
      · obtain ⟨y,hy,hy'⟩ := mem_image.mp h₁
        have := (minus y hy).1
        obtain ⟨z,hz,b,hb,hyb⟩ := wx y hy
        exact ha x hx d hd' z hz _ (portWing hb).2 (by omega)
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,streetOnly h hn⟩
  · intro y hy
    obtain ⟨x,hx,b,hb,rfl⟩ := wx y hy
    have := hz x hx
    have := small b hb
    omega
  · apply card_image_of_injOn
    intro x hx y hy he
    change face n (x+S v) = face n (y+S v) at he
    have hx' := (plus x hx).1
    have hy' := (plus y hy).1
    omega
  · intro p hp
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    refine mem_filter.mpr ⟨(plus x hx).2.1,?_⟩
    rw [face,hn,show H v + S v - (x+S v) = H v - x by ring]
    obtain ⟨z,hz,b,hb,rfl⟩ := wx x hx
    exact ((h.centers z hz).2.1 b hb).1
  · intro p hp
    rcases mem_union.mp hp with hp|hp <;> obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    · refine mem_filter.mpr ⟨(plus x hx).2.1,?_⟩
      rw [(plus x hx).2.2]
      obtain ⟨z,hz,b,hb,rfl⟩ := wx x hx
      rw [add_assoc]
      exact (h.centers z hz).2.2.1 _ (portWing hb).1
    · refine mem_filter.mpr ⟨(minus x hx).2.1,?_⟩
      rw [(minus x hx).2.2]
      obtain ⟨z,hz,b,hb,rfl⟩ := wx x hx
      rw [add_assoc]
      exact (h.centers z hz).2.2.1 _ (portWing hb).2
  · apply disjoint_left.mpr
    intro q hq hq'
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hq
    have hp := (mem_filter.mp hq').2
    rw [face,hn,show H v + S v - (x + -S v) = H v + 2*S v - x by ring] at hp
    obtain ⟨z,hz,b,hb,rfl⟩ := wx x hx
    exact ((h.centers z hz).2.1 b hb).2 hp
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
    have he := (hc x hx d (hd d hd')).1
    exact ⟨_,good x hx d hd',by rw [he]; ring⟩
  · rintro x ⟨e,he,rfl⟩
    exact noFive (by omega) (mem_sdiff.mp he).1

end OrbitH
