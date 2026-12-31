import Conjectures.TriangleLogSaving.Gc06.Products
import Conjectures.TriangleLogSaving.Gc06.Arena

-- Adapted from our GR07 with original credits.
-- Adapted from our GB04 with original credits.
-- Adapted from our GB03 with original credits.
-- Adapted from our GQ03 with original credits.
-- Adapted from our GQ10 Street.

-- Adapted from our GQ05 Street, based on our GL06 Street.
-- Arena and least factor estimates adapted from our Gr05 Shape, Loss and Guarded.
open Finset Filter Real
open scoped BigOperators Classical Topology
noncomputable section
namespace TileC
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

-- The size estimate also adapts our GR07 ShapeLaw (GB04, GB03, GQ03, GQ10, GQ05).
private theorem streetSize {k N m : ℕ} {v : V k} (h : Ready N m v) :
    N ≤ v.n ∧ v.n ≤ 23*N ∧ 1024 ≤ v.n ∧ Even (v.n) := by
  have := h.ran.big
  have hh := h.ran.hh
  have hs := h.ran.ss
  have hp := h.par
  unfold V.n
  rw [Nat.even_iff]
  omega


theorem faceInfo {k N m : ℕ} {v : V k} (h : Ready N m v) (x : ℤ) (hx : x ∈ v.Z)
    (a : ℤ) (ha : -2*v.S ≤ a ∧ a ≤ 2*v.S) :
    (face v.n (x+a):ℤ) = v.n-(x+a) ∧ face v.n (x+a) ∈ arena v.n ∧
    v.n-face v.n (x+a) = (x+a).toNat := by
  have hz := (h.centers x hx).1
  have hs := h.ran.ss
  have hh := h.ran.hh
  have hg := h.ran.big
  simp only [face, V.n]
  refine ⟨by omega, mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩, by omega⟩

private lemma streetOnly {k N m : ℕ} {v : V k} (h : Ready N m v)
    (hn : (v.n:ℤ) = v.H + v.S) :
    ∃ f : ℤ → ℤ, ∀ t : ℤ, t ∉ allF v.s → ∃ x ∈ v.A, x+t ∉ mirror v.n v.E ∧
      ∀ y ∈ v.R, t+x-y ∉ allF v.s ∧ f t < f (t+x-y) := by
  obtain ⟨f, hf⟩ := h.only
  refine ⟨f, fun t ht => ?_⟩
  obtain ⟨x, hx, hp, hr⟩ := hf t ht
  refine ⟨x, hx, ?_, hr⟩
  rintro ⟨e, he, heq⟩
  have hex := (mem_sdiff.mp he).2
  rcases hp with hm | hnpass
  · have wide (b : ℤ) (hb : b ∈ seed v.s) : x+b ∈ v.X :=
      (products h.toDry).2.1 x (mem_insert_of_mem (mem_union_right _ hx)) b hb
    rcases mem_union.mp hm with hp | hp <;> obtain ⟨b, hb, rfl⟩ := mem_image.mp hp
    · exact hex (mem_union_left _ (mem_union_right _ (mem_image.mpr
        ⟨_, wide b hb, by unfold face; omega⟩)))
    · exact hex (mem_union_right _ (mem_image.mpr ⟨_, wide b hb, by unfold face; omega⟩))
  · obtain ⟨ha,hw⟩ := mem_filter.mp (mem_sdiff.mp he).1
    have hh := (mem_filter.mp ha).2.2
    exact hnpass ⟨by omega, by omega, by rw [show (x+t).toNat = v.n-e by omega]; exact hw⟩

private lemma portWing {k : ℕ} {v : V k} {b : ℤ} (hb : b ∈ seed v.s) :
    b + v.S ∈ ports v.s v.S ∧ b + -v.S ∈ ports v.s v.S := by
  rw [← sub_eq_add_neg]
  exact ⟨mem_union_left _ (mem_image_of_mem _ hb), mem_union_right _ (mem_image_of_mem _ hb)⟩

theorem street {k N m : ℕ} {v : V k} (h : Ready N m v) :
   N ≤ v.n ∧ v.n ≤ 23*N ∧ 1024 ≤ v.n ∧ Even v.n ∧
   (∀ x ∈ v.X, 1 ≤ x - v.S ∧ x + v.S < v.n) ∧
   v.P.card = v.X.card ∧ v.P ⊆ Aset v.n ∧ v.P ∪ v.Q ⊆ Bset v.n ∧ Disjoint v.Q (Aset v.n) ∧
   (∃ s : ℤ, s ≠ 0 ∧ ∀ z : ℤ, (∃ p ∈ v.P, z = (p:ℤ)+s) ↔ ∃ q ∈ v.Q, z = (q:ℤ)) ∧
   (∀ x ∈ v.Z, ∀ d ∈ allF v.s, x+d ∈ mirror v.n v.E) ∧
   (∀ x ∈ mirror v.n v.E, x % 5 ≠ 0) ∧
   ∃ f : ℤ → ℤ, ∀ t : ℤ, t ∉ allF v.s → ∃ x ∈ v.A, x+t ∉ mirror v.n v.E ∧
      ∀ y ∈ v.R, t+x-y ∉ allF v.s ∧ f t < f (t+x-y) := by
  obtain ⟨hN,hN',hl,hev⟩ := streetSize h
  refine ⟨hN,hN',hl,hev,?_⟩
  have ha := (spatial h.toDry).2.2.2.2.2.2
  have hz (x) (hx : x ∈ v.Z) := (h.centers x hx).1
  have hs := h.ran.ss
  have hh := h.ran.hh
  have hn : (v.n:ℤ) = v.H + v.S := Int.toNat_of_nonneg (by omega)
  have wx (y : ℤ) (hy : y ∈ v.X) : ∃ x ∈ v.Z, ∃ b ∈ seed v.s, x+b=y := by
    simpa only [mem_biUnion,mem_image] using (mem_filter.mp hy).1
  have small (b : ℤ) (hb : b ∈ seed v.s) : -v.S ≤ b ∧ b ≤ v.S := by
    have := h.tiny b (mem_union_right _ (mem_union_left _ hb))
    have := le_abs_self b
    have := neg_le_abs b
    omega
  have hc := faceInfo h
  have side (y : ℤ) (hy : y ∈ v.X) (a : ℤ) (hab : -v.S ≤ a ∧ a ≤ v.S) :
      (face v.n (y+a):ℤ) = v.n-(y+a) ∧ face v.n (y+a) ∈ arena v.n ∧
      v.n-face v.n (y+a) = (y+a).toNat := by
    obtain ⟨x,hx,b,hb,rfl⟩ := wx y hy
    rw [add_assoc]
    exact hc x hx _ (by have := small b hb; omega)
  have plus (x : ℤ) (hx : x ∈ v.X) := side x hx v.S (by omega)
  have minus (x : ℤ) (hx : x ∈ v.X) := side x hx (-v.S) (by omega)
  have hd (d : ℤ) (hd : d ∈ allF v.s) : -2*v.S ≤ d ∧ d ≤ 2*v.S := by
    have := h.tiny d (mem_union_right _ (mem_union_right _ hd))
    have := le_abs_self d
    have := neg_le_abs d
    omega
  have good (x : ℤ) (hx : x ∈ v.Z) (d : ℤ) (hd' : d ∈ allF v.s) :
      face v.n (x+d) ∈ v.E := by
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
    change face v.n (x+v.S) = face v.n (y+v.S) at he
    have hx' := (plus x hx).1
    have hy' := (plus y hy).1
    omega
  · intro p hp
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    refine mem_filter.mpr ⟨(plus x hx).2.1,?_⟩
    rw [face,hn,show v.H + v.S - (x+v.S) = v.H - x by ring]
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
    rw [face,hn,show v.H + v.S - (x + -v.S) = v.H + 2*v.S - x by ring] at hp
    obtain ⟨z,hz,b,hb,rfl⟩ := wx x hx
    exact ((h.centers z hz).2.1 b hb).2 hp
  · refine ⟨2*v.S,by omega,fun z => ⟨?_,?_⟩⟩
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

end TileC
