import Conjectures.Cuts.Refute8a0a32cc27f79896b89fd3f5.Redundant

namespace OT03
open Finset
open scoped Classical

/- In the last block no active row covers all four tests. If two
   different directions occur, only directions 3, 4 and 5 can occur
   and the pair still misses a test. Three such directions obey one
   linear relation. -/
private structure Chosen (H : Family) (C : Finset ℕ) (k : ℕ) : Prop where
  mem : C ∈ H
  key : block (mark C) = 8
  table : (mark C,k) ∈ special
  bound : k < 32
  tag : color C k
  miss : ∃ i ∈ finals, flag (mark C) i = false

variable {H : Family}

private lemma plane_dep (v : valid H) {C F G : Finset ℕ}
    (a : Chosen H C 3) (b : Chosen H F 4) (c : Chosen H G 5)
    (h₁ : F ≠ C) (h₂ : G ≠ C) : redundant H 8 := by
  refine ⟨C,a.mem,a.key,?_⟩
  intro u z
  exact plane (v C a.mem).1.1 (v F b.mem).1.1 (v G c.mem).1.1
    a.tag b.tag c.tag u (z F b.mem b.key h₁) (z G c.mem c.key h₂)

private lemma order_of_three {k l m : ℕ}
    (hk : k = 3 ∨ k = 4 ∨ k = 5) (hl : l = 3 ∨ l = 4 ∨ l = 5)
    (hm : m = 3 ∨ m = 4 ∨ m = 5) (kl : k ≠ l) (km : k ≠ m) (lm : l ≠ m) :
      (k = 3 ∧ l = 4 ∧ m = 5) ∨ (k = 3 ∧ l = 5 ∧ m = 4) ∨
      (l = 3 ∧ k = 4 ∧ m = 5) ∨ (l = 3 ∧ m = 4 ∧ k = 5) ∨
      (m = 3 ∧ k = 4 ∧ l = 5) ∨ (m = 3 ∧ l = 4 ∧ k = 5) := by
  rcases hk with rfl|rfl|rfl <;> rcases hl with rfl|rfl|rfl <;>
    rcases hm with rfl|rfl|rfl <;> first | contradiction | decide

set_option maxHeartbeats 1200000 in
lemma last_group (v : valid H) (s : both H) (r : ∀ C ∈ H, regular C) :
    redundant H 8 := by
  by_contra hn
  have choose (i : ℕ) (hi : i ∈ finals) :
      ∃ C k, Chosen H C k ∧ flag (mark C) i = true := by
    have hh : i < 14 ∧ part i = 8 :=
      (by decide : ∀ j ∈ finals, j < 14 ∧ part j = 8) i hi
    obtain ⟨C,hc,p⟩ := need s.2 i hh.1
    have hb := (assign (r C hc) hh.1 p).trans hh.2
    obtain ⟨k,hk,lk,ck,miss⟩ := end_shape (v C hc).1 (r C hc) hb
      (live_of_minimal v hn hc hb)
    exact ⟨C,k,⟨hc,hb,hk,lk,ck,miss⟩,p⟩
  have sepDir {C F k l} (a : Chosen H C k) (b : Chosen H F l) (d : F ≠ C) : k ≠ l := by
    rintro rfl
    exact distinct_dir v hn a.mem b.mem a.key b.key d a.bound a.tag b.tag
  obtain ⟨C,k,a,_⟩ := choose 10 (by decide)
  obtain ⟨i,hi,z⟩ := a.miss
  obtain ⟨F,l,b,t⟩ := choose i hi
  have fc : F ≠ C := by rintro rfl; simp [z] at t
  have kl := sepDir a b fc
  obtain ⟨hk,hl,j,hj,z₁,z₂⟩ := pair_rule v s.1 a.mem b.mem a.table b.table kl
  obtain ⟨G,m,c,u⟩ := choose j hj
  have gc : G ≠ C := by rintro rfl; simp [z₁] at u
  have gf : G ≠ F := by rintro rfl; simp [z₂] at u
  have km := sepDir a c gc
  have lm := sepDir b c gf
  have hm := (pair_rule v s.1 a.mem c.mem a.table c.table km).2.1
  have arrangements := order_of_three hk hl hm kl km lm
  apply hn
  rcases arrangements with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact plane_dep v a b c fc gc
  · exact plane_dep v a c b gc fc
  · exact plane_dep v b a c fc.symm gf
  · exact plane_dep v b c a gf fc.symm
  · exact plane_dep v c a b gc.symm gf.symm
  · exact plane_dep v c b a gf.symm gc.symm

end OT03
