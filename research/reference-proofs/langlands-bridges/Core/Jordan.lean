import Conjectures.LanglandsBridges.SatakeMultiplicativeJordanFunctor
import Conjectures.LanglandsBridges.BridgeCyclicJordanEnvelope
open Conjectures.LanglandsBridges
noncomputable section
namespace LiuJordan
abbrev MatUnits (n : ℕ) := (Matrix (Fin n) (Fin n) ℂ)ˣ
abbrev Poly (n : ℕ) := MvPolynomial (Bool × Fin n × Fin n) ℂ
variable {m n : ℕ}
def eval (g : MatUnits n) (P : Poly n) :=
  MvPolynomial.eval (fun s => (if s.1 then g else g⁻¹).val s.2.1 s.2.2) P
def Semi (g : MatUnits n) := Module.End.IsSemisimple g.val.toLin'
def Uni (g : MatUnits n) := IsNilpotent (g.val - 1)
def Closed (L : Subgroup (MatUnits m)) : Prop :=
  ∀ g, (∀ P : Poly m, (∀ x ∈ L, eval x P = 0) → eval g P = 0) → g ∈ L
def Regular (L : Subgroup (MatUnits m)) (f : L →* MatUnits n) : Prop :=
  ∃ P : Fin n → Fin n → Poly m, ∀ x : L, ∀ i j, (f x).val i j = eval x.val (P i j)

theorem split (L : Subgroup (MatUnits m)) (h : Closed L) (g : L) :
    ∃ s u : L, Commute s u ∧ g = s*u ∧ Semi s.val ∧ Uni u.val := by
  obtain ⟨s,u,c,e,hs,hu,hd⟩ := BridgeCyclicJordanEnvelope ℂ m g.val
  have hin (a b : ℤ) : s^a*u^b ∈ L := by
    apply h
    intro P hp
    exact hd P (fun r => hp _ (L.pow_mem g.property r)) a b
  have h1 : s ∈ L := by simpa using hin 1 0
  have h2 : u ∈ L := by simpa using hin 0 1
  exact ⟨⟨s,h1⟩,⟨u,h2⟩,Subtype.ext c.eq,Subtype.ext e,hs,hu⟩

theorem unique {s u a b : MatUnits m} (c : Commute s u) (hs : Semi s) (hu : Uni u)
    (d : Commute a b) (ha : Semi a) (hb : Uni b) (e : a*b = s*u) : a = s ∧ b = u := by
  let L : Subgroup (MatUnits m) := ⊤
  let P := fun i j => (MvPolynomial.X (true,i,j) : Poly m)
  have he (g : L) (i j) : g.val.val i j = eval g.val (P i j) := by simp [P,eval]
  exact (SatakeMultiplicativeJordanFunctor ℂ m m L L.subtype P he
    ⟨s,trivial⟩ ⟨u,trivial⟩ (Subtype.ext c.eq) hs hu).2.2 a b d ha hb e

variable {G : Type} [Group G]
structure Realization (G : Type) [Group G] where
  n : ℕ
  ι : G →* MatUnits n
  faithful : Function.Injective ι
  closed : Closed ι.range

namespace Realization
variable (R : Realization G)
def factor (x : G) := (split _ R.closed (R.ι.rangeRestrict x)).choose

def part (x : G) : G := (R.factor x).property.choose

theorem matrix (x : G) : R.ι (R.part x) = (R.factor x).val :=
  (R.factor x).property.choose_spec

theorem constant (x : G) (hx : Semi (R.ι x)) : R.part x = x := by
  obtain ⟨u,c,e,hs,hu⟩ := (split _ R.closed (R.ι.rangeRestrict x)).choose_spec
  apply R.faithful
  rw [matrix]
  exact (unique (s := (R.factor x).val) (u := u.val) (a := R.ι x) (b := 1)
    (congrArg Subtype.val c.eq) hs hu (Commute.one_right _) hx
    (by simp [Uni]) (by rw [mul_one];exact congrArg Subtype.val e)).1.symm

theorem natural {L : Subgroup (MatUnits m)} (f : L →* G) (hf : Regular L (R.ι.comp f))
    {s u : L} (c : Commute s u) (hs : Semi s.val) (hu : Uni u.val) :
    R.part (f (s*u)) = f s := by
  obtain ⟨P,hP⟩ := hf
  obtain ⟨v,cv,ev,hsv,huv⟩ := (split _ R.closed (R.ι.rangeRestrict (f (s*u)))).choose_spec
  apply R.faithful
  rw [matrix]
  exact (SatakeMultiplicativeJordanFunctor ℂ m R.n L (R.ι.comp f) P hP s u c hs hu).2.2
    _ v.val (congrArg Subtype.val cv.eq) hsv huv (congrArg Subtype.val ev.symm) |>.1
end Realization
end LiuJordan
#print axioms LiuJordan.Realization.constant
#print axioms LiuJordan.Realization.natural
