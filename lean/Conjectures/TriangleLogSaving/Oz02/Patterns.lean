import Conjectures.TriangleLogSaving.Oz02.Model

namespace OZFinite
open Finset

def extra (j : ℕ) : Finset ℕ :=
  if j = 0 then {29,50} else
  if j = 1 then {29,68} else
  if j = 2 then {50,68} else
  if j = 3 then {29,87,108} else
  if j = 4 then {50,87,108} else {68,87,108}

def inside : Finset (Finset ℕ) :=
  {{29,50},{29,68},{50,68},{29,87,108},{50,87,108},{68,87,108}}

def star := inside.filter fun C => 50 ∈ C

def u133 : Finset ℕ := {19,20,29,31,65}
def u140 : Finset ℕ := {1,29,53,90}
def u165 : Finset ℕ := {29,50,68,87,108}
def u65 : Finset ℕ := {68,144}
def u126 : Finset ℕ := {21,38,41,54,68}
def u68 : Finset ℕ := {87,122}
def u135 : Finset ℕ := {7,10,56,87,105}

def anchors : Finset (Finset (Finset ℕ)) :=
  {{u133,u140,u165},{u65,u126,u165},{u68,u135,u165}}

def additions (m : ℕ) : Finset (Finset ℕ) :=
  ((range 6).filter fun j => m.testBit j).image extra

set_option maxRecDepth 350000 in
set_option maxHeartbeats 80000000 in
theorem all_choices : inside.powerset = (range 64).image additions := by decide +kernel

set_option maxRecDepth 350000 in
set_option maxHeartbeats 80000000 in
theorem extra_rows : ∀ j : Fin 6, ouRow (181+j.val) = extra j.val := by decide +kernel

def Fits (m n : ℕ) : Prop := ∀ j ∈ range 6, m.testBit j = true → n.testBit j = true

theorem valid_mono {s : Bool} {m n : ℕ} (hm : Valid s m) (h : Fits m n) : Valid s n := by
  intro e he w v hw hv hread
  apply hm e he w v hw hv
  intro i hi hl hne
  apply hread i hi _ hne
  simp only [included,Bool.or_eq_true,decide_eq_true_eq] at hl ⊢
  exact hl.imp_right (h (i-181) (mem_range.mpr (by omega)))

theorem erase_one {m : ℕ} (n e : ℕ) (hm : Valid true m)
    (h : ∀ i : Fin 187, i.val ≠ e → included m i.val = true → included n i.val = true) :
    Valid false n := by
  intro j hj w v hw hv hread
  have hj' : j = 187 := hj.resolve_left (by decide)
  apply hm e (Or.inl rfl) w v hw hv
  intro i hi hl hne
  exact hread i hi (h ⟨i,hi⟩ hne hl) (by omega)

def loI : Finset ℕ := {5,17,20,35,41,14,26,42,50,44}
def loS : Finset ℕ := {21,47,59,62}
def hiI : Finset ℕ := {33,18,12,11,38,56}
def hiS : Finset ℕ := {15,39,27,43,51,45,57,30,46,54,58,60}

def ShapeI (H : Finset (Finset ℕ)) : Prop :=
  4 ≤ H.card ∨ (H.card = 2 ∧ H ⊆ star) ∨
    (H.card = 3 ∧ ¬ ∃ F ∈ anchors, ∃ x ∈ range 171, ∀ U ∈ F ∪ H, x ∈ U)

def ShapeS (H : Finset (Finset ℕ)) : Prop := star ⊆ H ∨ 5 ≤ H.card

def covered (m : ℕ) (p : Prop) (lo hi : Finset ℕ) : Prop :=
  (p → ∃ k ∈ lo, Fits k m) ∧ (¬ p → ∃ k ∈ hi, Fits m k)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 80000000 in
theorem coverage :
    ∀ m : Fin 64, covered m.val (ShapeI (additions m.val)) loI hiI ∧
      covered m.val (ShapeS (additions m.val)) loS hiS := by
  unfold covered ShapeI ShapeS Fits
  decide +kernel

theorem final_step {s : Bool} {m : ℕ} {p : Prop} {lo hi : Finset ℕ}
    (h : covered m p lo hi) (yes : ∀ k ∈ lo, Valid s k)
    (no : ∀ k ∈ hi, ¬ Valid s k) : Valid s m ↔ p := by
  constructor
  · intro hv
    by_contra hn
    obtain ⟨k,hk,hf⟩ := h.2 hn
    exact no k hk (valid_mono hv hf)
  · intro hp
    obtain ⟨k,hk,hf⟩ := h.1 hp
    exact valid_mono (yes k hk) hf

end OZFinite
