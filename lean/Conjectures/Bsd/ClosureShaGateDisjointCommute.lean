import Conjectures.Bsd.ClosureShaSeed01

/-!
Reference: openai/math revision 25d68c071b4859f800ddbe07a3d51f37830104d2
(Apache-2.0), lean/OAI/NumberTheory/ShaFiniteness/Flags/GateTools.lean:133--134,
OAI.NumberTheory.ShaFiniteness.Gate.On.commute.
The support condition gives the coordinatewise commutativity of two abstract
permutations of the tape when their address sets are disjoint.
-/

open OAI.NumberTheory.ShaFiniteness

private theorem gateExt {g h : Gate} (e : ∀ w, g.perm w=h.perm w) : g=h := by
  cases g
  cases h
  congr
  exact Equiv.ext e

theorem Conjectures.Bsd.ClosureShaGateDisjointCommute : (∀ {I J : Set ℕ} {g h : OAI.NumberTheory.ShaFiniteness.Gate}, g.On I → h.On J → Disjoint I J → Commute g h) := by
  intro I J g h hg hh hd
  change g*h=h*g
  apply gateExt
  intro w
  funext i
  change g (h w) i = h (g w) i
  by_cases hi : i∈I
  · have hJ : i∉J := fun hj => Set.disjoint_left.mp hd hi hj
    have ha : Agree I (h w) w :=
      fun j hj => hh.out w (fun hj' => Set.disjoint_left.mp hd hj hj')
    exact (hg.agree ha i hi).trans (hh.out (g w) hJ).symm
  · by_cases hj : i∈J
    · have ha : Agree J (g w) w :=
        fun k hk => hg.out w (fun hk' => Set.disjoint_left.mp hd hk' hk)
      exact (hg.out (h w) hi).trans (hh.agree ha i hj).symm
    · rw [hg.out (h w) hi, hh.out w hj, hh.out (g w) hj, hg.out w hi]
