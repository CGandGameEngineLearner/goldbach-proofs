import Mathlib
import Conjectures.SunTwentyFour.LowDenominatorPruningAndShellAssembly.LinearSlots
import Conjectures.SunTwentyFour.LowDenominatorPruningAndShellAssembly.Quartic

noncomputable section
open Finset Polynomial Module
open scoped Classical
namespace SunLow

abbrev Params (q d : ℕ) := Fin 4 → Fin (d+59) → ZMod q

def SectionFamily {q : ℕ} [Fact q.Prime] (G : Polynomial (ZMod q)) (b : ZMod q)
    (d : ℕ) (t : Clo q) : Prop :=
  let U := orbitModel G b
  let l := 3*d+256
  ∃ Z : Params q d → Multiset (Point G b),
    (∀ v, Z v ∈ U.divisors (d+l)) ∧
    (∀ D ∈ U.divisors d, LinearSlots (ZMod q) d Z D) ∧
    (∀ E ∈ U.divisors l, LinearSlots (ZMod q) l Z E) ∧
    ∀ v, ((Z v).map (fun x => x.val.2⁻¹)).sum = t

def FamilyGoal : Prop :=
  ∀ (q : ℕ) [Fact q.Prime], 3 < q →
    ∀ (G : Polynomial (ZMod q)) (b : ZMod q), 3 ≤ G.natDegree → G.natDegree ≤ 4 →
      G.Separable → b ≠ 0 → ∀ d : ℕ, 256 < d → ∀ t ∈ ({0,1} : Finset (Clo q)),
        SectionFamily G b d t

lemma room {d : ℕ} (hd : 256 < d) :
    d+(3*d+256) = 4*(d+64) ∧ d+100 ≤ 4*(d+59) ∧ 3*d+256+100 ≤ 4*(d+59) := by
  omega

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
theorem pairing_of_families (h : FamilyGoal) : Pairing := by
  refine ⟨8,?_⟩
  intro q hq h3 G b hl hu hs hb d hd
  let r := finrank (ZMod q) (Params q d)
  let l := 3*d+256
  refine ⟨l,Fintype.card (ZMod q)^(r-d),Fintype.card (ZMod q)^(r-l),
    pow_pos Fintype.card_pos _,?_⟩
  intro t ht
  obtain ⟨Z,hz,hD,hE,hsum⟩ := h q h3 G b hl hu hs hb d hd t ht
  exact affine_pair (K:=ZMod q) (V:=Params q d) (d:=d) (l:=l) (orbitModel G b) Z hz hD hE (fun x => x.val.2⁻¹) t hsum

theorem prime_of_families (h : FamilyGoal) : PrimeBound :=
  prime_of_pairing (pairing_of_families h)

end SunLow
