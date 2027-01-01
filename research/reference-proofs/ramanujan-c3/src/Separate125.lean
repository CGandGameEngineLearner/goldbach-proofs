import RootBall125
namespace ResearchSupport.Defs.Ramanujan.C3.DegreeRoot
open Polynomial Topology Filter
noncomputable section
variable {K : Type} [NormedField K] [IsAlgClosed K]
variable [IsUltrametricDist K]

omit [IsAlgClosed K] [IsUltrametricDist K] in
theorem separate (K : Type) [NormedField K] (d : ℕ) (hd : 0 < d) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ x : Kˣ, ‖(x : K)-1‖ < ε → x^d = 1 → x = 1 := by
  classical
  let S := ((nthRoots d (1 : K)).toFinset.erase 1)
  have h1 : (1 : K) ∈ (S : Set K)ᶜ := by simp [S]
  obtain ⟨r,hr,he⟩ := Metric.mem_nhds_iff.mp
    (S.finite_toSet.isClosed.isOpen_compl.mem_nhds h1)
  refine ⟨min r 1,lt_min hr zero_lt_one,min_le_right _ _,?_⟩
  intro x hx hd'
  by_contra hn
  have hx' : (x : K) ∈ Metric.ball (1 : K) r := by
    rw [Metric.mem_ball,dist_eq_norm]
    exact hx.trans_le (min_le_left _ _)
  apply he hx'
  exact Finset.mem_erase.mpr ⟨fun e => hn (Units.ext e),Multiset.mem_toFinset.mpr
    ((mem_nthRoots hd).mpr (by rw [← Units.val_pow_eq_pow_val,hd'];rfl))⟩

omit [IsAlgClosed K] [IsUltrametricDist K] in
theorem pow_injective {d : ℕ} (S : Subgroup Kˣ)
    (h : ∀ x ∈ S, x^d = 1 → x = 1) :
    Function.Injective (fun x : S => (x.val)^d) := by
  intro x y he
  exact Subtype.ext (div_eq_one.mp (h (x.val / y.val) (S.div_mem x.property y.property)
    (by rw [div_pow];exact div_eq_one.mpr he)))

#print axioms separate
#print axioms pow_injective
