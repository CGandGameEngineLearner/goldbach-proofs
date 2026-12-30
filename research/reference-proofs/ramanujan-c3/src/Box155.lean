import Batch155
namespace ResearchSupport.Defs.Ramanujan.C3.JointSelection
open Module Filter Topology
noncomputable section
variable {r : ℕ} {I J : Type}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

structure BoxData (s : Finset I) (U : I → End ℂ E) (d : I → ℂ) (P : E → Prop) where
  r : ℕ
  J : Type
  t : Finset J
  w : I → J → ℂ
  u : I → J → Lattice r
  value : ∀ i ∈ s, d i = ∑ j ∈ t, w i j
  B : ℕ
  bound : ∀ i ∈ s, ∀ j ∈ t, u i j ∈ cube r B
  realize : ∀ᶠ n in atTop, ∃ (x : Lattice r → E) (M : ℝ), 0 < M ∧
    Flat x (cube r n) M ∧ P (∑ a ∈ cube r n, x a) ∧
    ∀ i ∈ s, (∀ j ∈ t, Flat x (moveCube r n (u i j)) M) ∧
      U i (∑ a ∈ cube r n, x a) =
        ∑ j ∈ t, w i j • (∑ a ∈ moveCube r n (u i j), x a)

theorem core_subset (r m B : ℕ) : cube r m ⊆ cube r (m+B) := by
  intro a ha
  apply cube_mem.mpr
  intro i
  obtain ⟨l,h⟩ := cube_mem.mp ha i
  omega

theorem box_approx {s : Finset I} {U : I → End ℂ E} {d : I → ℂ} {P : E → Prop}
    (D : BoxData s U d P) {η : ℝ} (hp : 0 < η) :
    ∃ z, P z ∧ residual s U d z < (η/3)^2 * ‖z‖^2 := by
  obtain ⟨δ,hd,hc⟩ := small_cost D.t D.w s hp
  have h0 : 1 - δ^2 < 1 := sub_lt_self _ (sq_pos_of_pos hd)
  have h1 := (core_ratio D.r D.B).eventually (lt_mem_nhds h0)
  obtain ⟨m,hr,x,M,hm,hx,hz,hu⟩ :=
    (h1.and ((tendsto_add_atTop_nat D.B).eventually D.realize)).exists
  let z := ∑ a ∈ cube D.r (m+D.B), x a
  let y := fun i j => ∑ a ∈ moveCube D.r (m+D.B) (D.u i j), x a
  have hn : 0 < ‖z‖ := hx.positive hm (cube_pos _ _)
  refine ⟨z,hz,?_⟩
  have eq : residual s U d z = residual s U (fun i => ∑ j ∈ D.t, D.w i j) z := by
    unfold residual
    apply Finset.sum_congr rfl
    intro i hi
    rw [D.value i hi]
  rw [eq]
  refine lt_of_le_of_lt (batch_bound s D.t D.w U z y δ (fun i hi => (hu i hi).2) ?_)
    (mul_lt_mul_of_pos_right hc (sq_pos_of_pos hn))
  intro i hi j hj
  exact shifted_bound hx ((hu i hi).1 j hj) hm (core_move (D.bound i hi j hj) m)
    (core_subset _ _ _) (cube_pos _ _) (move_card _ _) hd hr

#print axioms box_approx
