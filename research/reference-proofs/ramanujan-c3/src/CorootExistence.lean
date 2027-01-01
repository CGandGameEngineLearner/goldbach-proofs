import CorootWeight
namespace ResearchSupport.Defs.Ramanujan.C3.RootPair
open Matrix
noncomputable section
variable {K : Type} [Field K]

variable {n r : ℕ} {J : Subgroup (GLPoints n K)} {T : TorusChart r J} {a : Weight r}

theorem exponent_zero [IsAlgClosed K] (m : ℤ) (h : ∀ z : Kˣ, z ^ m = 1) : m = 0 := by
  have aux (d : ℕ) (hd : 0 < d) (he : ∀ z : Kˣ, z ^ d = 1) : False := by
    obtain ⟨x,hx'⟩ := (Set.finite_singleton (1 : K)).insert 0 |>.exists_notMem
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff,not_or] at hx'
    obtain ⟨hx,h1⟩ := hx'
    obtain ⟨s,e⟩ := WeylLift.split_divisible (r := 1) d hd (fun _ => Units.mk0 x hx)
    have q : s 0 ^ d = Units.mk0 x hx := congrFun e 0
    rw [he] at q
    exact h1 (congrArg Units.val q.symm)
  by_contra hn
  apply aux m.natAbs (by omega)
  intro z
  rw [← zpow_natCast,Int.natCast_natAbs]
  rcases le_total 0 m with hp|hp
  · rw [abs_of_nonneg hp,h]
  · rw [abs_of_nonpos hp,_root_.zpow_neg,h,inv_one]

theorem paired_coroot [IsAlgClosed K] (p : Pair T a) :
    ∃ b : Weight r, CorootOf T a b ∧ ∀ z : Kˣ, p.diagonal z = coEval b z := by
  obtain ⟨b,hb⟩ := p.cocharacter
  refine ⟨b,⟨?_,p.ρ (flip 1),p.flip_inside 1,?_⟩,hb⟩
  · apply sub_eq_zero.mp
    apply exponent_zero (K := K)
    intro z
    rw [_root_.zpow_sub,← eval_pair,← hb,p.diagonal_weight,_root_.zpow_ofNat,mul_inv_cancel]
  · intro t
    rw [p.reflect,hb,div_eq_mul_inv]
    congr 2
    funext i
    simp [coEval]
