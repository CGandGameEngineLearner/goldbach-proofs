import Conjectures.TriangleLogSaving.Os04.Finish

namespace F.OX
open Finset
open scoped Classical

def group : ℕ → List ℕ
  | 0 => [4690]
  | 10 => [2672]
  | 17 => [1848,1856]
  | 21 => [849]
  | 22 => [2294,2295,2296,2297,2298,2299,2300,2301,2302,2303,2304,2305,
           2306,2307,2308,2309,2310,2311,2312,2313,2314,2315,2316,2317,
           2318,2319,2320,2321,2322,2323,2324,2733,3085,3095]
  | 23 => [3090,3091,3092,3093,3096,3097,3098,3099,3419,3516,3517,3518,
           3519,3522,3523,3524,4470,4471,4472,4473,4474,4475,4476,4477,4478]
  | 25 => [4219,4220,4221,4222,4223,4224,4225,4226]
  | 26 => [4117]
  | _ => []

def Params (i j u v : ℕ) := i ∈ group 17 ∧ j ∈ group 22 ∧ u ∈ group 23 ∧ v ∈ group 25 ∧
  (i = 1848 ∨ (j ≠ 3085 ∧ j ≠ 3095))

instance (i j u v : ℕ) : Decidable (Params i j u v) := by unfold Params; infer_instance

def passive (i j u v : ℕ) : Finset ℕ := {4690,2672,i,849,j,u,v,4117}
def cut (i : ℕ) := if (paint (extra i)).card ≤ 85 then paint (extra i) else D \ paint (extra i)
def deck (k i j u v : ℕ) := couple k ∪ (passive i j u v).image cut

def H₀ : Finset (Finset ℕ) := {{12,142},{80,86,90},{83,119,132},{0,17,30,63,135,141},{124,126,169},{46,121,131,164},{55,134,148},{83,91,135,139,158},{0,4,6,8,11,14,16,17,30,35,50,63,64,72,73,74,76,81,87,88,90,95,97,99,103,104,109,110,112,116,117,118,121,122,124,125,126,129,133,135,136,140,141,142,148,149,150,151,153,155,157,158,162,164,168,170},{164,165},{21,34,35,63,67,76,78,85,89,99,158,160},{37,43}}
def M₀ := B ∪ H₀
def pos := fun w : ℕ → ℝ => ∀ x ∈ D, 0 < w x
def eqD := fun w v : ℕ → ℝ => ∀ x ∈ D, w x = v x
def same := fun (M : Finset (Finset ℕ)) (w v : ℕ → ℝ) => ∀ C ∈ M, (lin C w)^2 = (lin C v)^2
noncomputable def diff := fun (M : Finset (Finset ℕ)) (w v : ℕ → ℝ) => M.filter fun C => lin C w ≠ lin C v
def exactSet := fun M F => ∃ w v, pos w ∧ pos v ∧ ¬ eqD w v ∧ same M w v ∧ diff M w v = F
noncomputable def family := (E.powersetCard 10).filter fun H => ten H ∧ fullRank (B ∪ H)
noncomputable def together := fun H => B.powersetCard 2 |>.filter fun F =>
  ∃ w v, pos w ∧ pos v ∧ ¬ eqD w v ∧ same (M₀ ∪ H) w v ∧ diff (M₀ ∪ H) w v = F
noncomputable def listH := family.filter fun H => (together H).Nonempty

end F.OX
