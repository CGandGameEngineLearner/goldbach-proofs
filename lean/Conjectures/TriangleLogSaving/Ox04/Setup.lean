import Conjectures.TriangleLogSaving.Ox04.Base
namespace OX4
open F Finset
open scoped Classical
noncomputable section
abbrev State := (ℕ × ℕ) × ℕ × ℕ
def p0 : Finset ℕ := {4690}
def p10 : Finset ℕ := {2672}
def p17 : Finset ℕ := {1848,1856}
def p21 : Finset ℕ := {849}
def p22 : Finset ℕ := {2294,2295,2296,2297,2298,2299,2300,2301,2302,2303,2304,2305,2306,2307,2308,2309,2310,2311,2312,2313,2314,2315,2316,2317,2318,2319,2320,2321,2322,2323,2324,2733,3085,3095}
def p23 : Finset ℕ := {3090,3091,3092,3093,3096,3097,3098,3099,3419,3516,3517,3518,3519,3522,3523,3524,4470,4471,4472,4473,4474,4475,4476,4477,4478}
def p25 : Finset ℕ := {4219,4220,4221,4222,4223,4224,4225,4226}
def p26 : Finset ℕ := {4117}

def stocks : Finset State :=
  ((p17 ×ˢ p22).filter fun q => ¬ (q.1 = 1856 ∧ (q.2 = 3085 ∨ q.2 = 3095))) ×ˢ (p23 ×ˢ p25)
def ids (q : State) : Finset ℕ := {4690,2672,q.1.1,849,q.1.2,q.2.1,q.2.2,4117}
def smallCode (i : ℕ) : ℕ :=
  if i ∈ ({4690,4478,4222,4224,4225,4226} : Finset ℕ) then extra i ^^^ F.full else extra i
def tile (i : ℕ) := paint (smallCode i)
def dry (q : State) := (ids q).image tile
def stages : Finset ℕ := {2,3,4,5,7,8,9,11}
def allIds := p0 ∪ p10 ∪ p17 ∪ p21 ∪ p22 ∪ p23 ∪ p25 ∪ p26

def forbidden (k : ℕ) : Finset ℕ :=
  if k = 5 then {3419,4219,4221,4223,4225}
  else {3419,4219,4220,4221,4222,4223,4225,4471,4473,4475,4477,4478}
def allowed (k : ℕ) (q : State) : Prop :=
  (k = 5 ∨ k = 2) ∧ q.2.1 ∉ forbidden k ∧ q.2.2 ∉ forbidden k
instance (k : ℕ) (q : State) : Decidable (allowed k q) := by unfold allowed; infer_instance

end
end OX4
