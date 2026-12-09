import Mathlib

/-! Finite occupancy consequences of the common-three-sum bounds for four signed
odd residue classes. The additive lemmas supplying `admissibleAt` are set out in
`OddEighteen.md`. The counts below are natural numbers. -/

namespace OddOccupancy

def cap (n : ℕ) : ℕ := if n = 5 then 3 else if n = 6 then 2 else 0

def admissibleAt (a b c d : ℕ) : Prop :=
  a + c ≤ 13 ∧ (0 < c ∨ 2 ≤ d → a ≤ 7) ∧ (0 < d → a ≤ 8) ∧
  (5 ≤ a → 0 < c → b ≤ 5) ∧ (5 ≤ a → 2 ≤ c → b ≤ cap a)

def profile (a b c d : ℕ) : Prop :=
  admissibleAt a b c d ∧ admissibleAt b c d a ∧ admissibleAt c d a b ∧ admissibleAt d a b c

def fits (a b c d : ℕ) : Prop :=
  a = 0 ∧ ((b = 0 ∧ 11 ≤ c ∧ c ≤ 13 ∧ d+c = 18) ∨ (b = 4 ∧ c = 7 ∧ d = 7))

def upToRotation (a b c d : ℕ) : Prop := fits a b c d ∨ fits b c d a ∨ fits c d a b ∨ fits d a b c

private instance (a b c d : ℕ) : Decidable (admissibleAt a b c d) := by unfold admissibleAt; infer_instance
private instance (a b c d : ℕ) : Decidable (profile a b c d) := by unfold profile; infer_instance
private instance (a b c d : ℕ) : Decidable (fits a b c d) := by unfold fits; infer_instance
private instance (a b c d : ℕ) : Decidable (upToRotation a b c d) := by unfold upToRotation; infer_instance

set_option maxRecDepth 10000 in
private theorem bounded_check : ∀ a b c : Fin 14,
    let d := 18 - (a.val + b.val + c.val)
    a.val+b.val+c.val+d=18 → profile a.val b.val c.val d → upToRotation a.val b.val c.val d := by
  decide +kernel

/-- The eighteen points leave four ordered occupancy patterns, up to cyclic rotation. -/
theorem four_patterns {a b c d : ℕ} (hn : a+b+c+d=18) (h : profile a b c d) : upToRotation a b c d := by
  have h₁ := h.1.1
  have h₂ := h.2.1.1
  have e : 18-(a+b+c)=d := by omega
  simpa only [e] using bounded_check ⟨a,by omega⟩ ⟨b,by omega⟩ ⟨c,by omega⟩
    (by simpa only [e] using hn) (by simpa only [e] using h)

/-- With only two occupied adjacent classes, splitting the larger by its first
nonconstant binary digit leaves the single possibility 7+4 opposite a successor of size 7. -/
theorem two_class_split {a b x y : ℕ} (hn : a+b=18) (hla : 11≤a) (hua : a≤13)
    (hs : x+y=a) (hyx : y≤x) (hx : x≤7)
    (hk : 5≤y → b≤cap x+cap y) : x=7 ∧ y=4 ∧ b=7 := by
  by_cases h₅ : 5≤y
  · specialize hk h₅
    unfold cap at hk
    split_ifs at hk <;> omega
  · omega

#print axioms four_patterns
#print axioms two_class_split

end OddOccupancy
