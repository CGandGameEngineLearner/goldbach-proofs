import Conjectures.TriangleLogSaving.Oa08.Screen

namespace OA08Frame
open Finset

set_option maxHeartbeats 245000000 in
set_option maxRecDepth 16384 in
lemma safe10 : safeRow 10 = true := by decide +kernel

set_option maxHeartbeats 245000000 in
set_option maxRecDepth 16384 in
lemma safe11 : safeRow 11 = true := by decide +kernel

set_option maxHeartbeats 245000000 in
set_option maxRecDepth 16384 in
lemma safe12 : safeRow 12 = true := by decide +kernel

set_option maxHeartbeats 245000000 in
set_option maxRecDepth 16384 in
lemma safe13 : safeRow 13 = true := by decide +kernel

set_option maxHeartbeats 245000000 in
set_option maxRecDepth 16384 in
lemma safe14 : safeRow 14 = true := by decide +kernel

set_option maxHeartbeats 245000000 in
set_option maxRecDepth 16384 in
lemma safe15 : safeRow 15 = true := by decide +kernel

set_option maxHeartbeats 245000000 in
set_option maxRecDepth 16384 in
lemma safe16 : safeRow 16 = true := by decide +kernel

set_option maxHeartbeats 245000000 in
set_option maxRecDepth 16384 in
lemma safe17 : safeRow 17 = true := by decide +kernel

set_option maxHeartbeats 245000000 in
set_option maxRecDepth 16384 in
lemma safe18 : safeRow 18 = true := by decide +kernel

set_option maxHeartbeats 245000000 in
set_option maxRecDepth 16384 in
lemma safe19 : safeRow 19 = true := by decide +kernel

set_option maxHeartbeats 245000000 in
set_option maxRecDepth 16384 in
lemma safe20 : safeRow 20 = true := by decide +kernel

set_option maxHeartbeats 245000000 in
set_option maxRecDepth 16384 in
lemma safe21 : safeRow 21 = true := by decide +kernel

set_option maxHeartbeats 245000000 in
set_option maxRecDepth 16384 in
lemma safe22 : safeRow 22 = true := by decide +kernel

set_option maxHeartbeats 245000000 in
set_option maxRecDepth 16384 in
lemma safe23 : safeRow 23 = true := by decide +kernel

set_option maxHeartbeats 245000000 in
set_option maxRecDepth 16384 in
lemma safe24 : safeRow 24 = true := by decide +kernel

set_option maxHeartbeats 245000000 in
set_option maxRecDepth 16384 in
lemma safe25 : safeRow 25 = true := by decide +kernel

set_option maxHeartbeats 245000000 in
set_option maxRecDepth 16384 in
lemma safe26 : safeRow 26 = true := by decide +kernel

set_option maxHeartbeats 245000000 in
set_option maxRecDepth 16384 in
lemma safe27 : safeRow 27 = true := by decide +kernel

lemma safe {i : ℕ} (hi : i < 28) : safeRow i = true := by
  have h : ∀ k : Fin 28, safeRow k.val = true := by
    intro k
    fin_cases k
    · exact safe0
    · exact safe1
    · exact safe2
    · exact safe3
    · exact safe4
    · exact safe5
    · exact safe6
    · exact safe7
    · exact safe8
    · exact safe9
    · exact safe10
    · exact safe11
    · exact safe12
    · exact safe13
    · exact safe14
    · exact safe15
    · exact safe16
    · exact safe17
    · exact safe18
    · exact safe19
    · exact safe20
    · exact safe21
    · exact safe22
    · exact safe23
    · exact safe24
    · exact safe25
    · exact safe26
    · exact safe27
  exact h ⟨i, hi⟩

lemma local_clash {p q : ℕ} (hp : p < 28) (hq : q < 28) (hpq : p ≤ q)
    {A : Finset ℕ} (ha : A ⊆ R p ∪ R q) (hc : 1 < A.card) (e : ℕ)
    (light : ∀ x ∈ A, ∀ i ∈ I, R i ∩ (R p ∪ R q) = {x} → i = e) :
    Clash (R p ∪ R q) A e := by
  have h0 := List.all_eq_true.mp (safe hp) q (List.mem_range.mpr hq)
  have h1 : screen (board p q) = true := by
    simpa only [show ¬ q < p from hpq.not_gt, decide_false, Bool.false_or] using h0
  rw [← board_eq hp hq] at ha light ⊢
  exact screen_ok h1 ha hc e light

lemma clash {p q : ℕ} (hp : p < 28) (hq : q < 28)
    {A : Finset ℕ} (ha : A ⊆ R p ∪ R q) (hc : 1 < A.card) (e : ℕ)
    (light : ∀ x ∈ A, ∀ i ∈ I, R i ∩ (R p ∪ R q) = {x} → i = e) :
    Clash (R p ∪ R q) A e := by
  rcases le_total p q with h | h
  · exact local_clash hp hq h ha hc e light
  rw [union_comm] at ha light ⊢
  exact local_clash hq hp h ha hc e light

end OA08Frame
