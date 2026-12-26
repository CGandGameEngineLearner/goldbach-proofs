import Conjectures.TriangleLogSaving.Os04.Finish
namespace OX4
open F Finset
open scoped Classical
noncomputable section
abbrev Cuts := Finset (Finset ℕ)
def H₀ : Finset (Finset ℕ) := {{12,142},{80,86,90},{83,119,132},{0,17,30,63,135,141},{124,126,169},{46,121,131,164},{55,134,148},{83,91,135,139,158},{0,4,6,8,11,14,16,17,30,35,50,63,64,72,73,74,76,81,87,88,90,95,97,99,103,104,109,110,112,116,117,118,121,122,124,125,126,129,133,135,136,140,141,142,148,149,150,151,153,155,157,158,162,164,168,170},{164,165},{21,34,35,63,67,76,78,85,89,99,158,160},{37,43}}
def M₀ := B ∪ H₀
def family := (E.powersetCard 10).filter fun H => ten H ∧ fullRank (B ∪ H)
def need := fun H => B.filter fun C => ¬fullRank ((B ∪ H).erase C)
def shared := B.filter fun C => ∀ H ∈ family, C ∈ need H
def oldfrag := M₀.filter fun C => ∃ U ∈ M₀, U ≠ C ∧ ¬fullRank ((M₀.erase C).erase U)
end
end OX4
