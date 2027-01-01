import Transition180
namespace ResearchSupport.Defs.Ramanujan.C3.Annulus
open Filter Topology
noncomputable section
variable {R : Type} [NormedCommRing R]

theorem relative_descent {I : Type} (S : I → Subring R)
    (hc : ∀ i, IsClosed (S i : Set R))
    (e : R) (hd : e ∈ closure (⋃ i, (S i : Set R))) (he : IsIdempotentElem e) : ∃ i, e ∈ S i := by
  obtain ⟨δ,hδ,h⟩ := polish_contract e he
  obtain ⟨x,hx,hdx⟩ := Metric.mem_closure_iff.mp hd δ hδ
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
  rw [dist_comm,dist_eq_norm] at hdx
  have step (n : ℕ) : ∃ y ∈ S i, ‖y-e‖ < (1/2 : ℝ)^n * δ := by
    induction n with
    | zero => exact ⟨x,hi,by simpa using hdx⟩
    | succ n ih =>
      obtain ⟨y,hy,hye⟩ := ih
      have hle : (1/2 : ℝ)^n * δ ≤ δ :=
        mul_le_of_le_one_left hδ.le (pow_le_one₀ (by norm_num) (by norm_num))
      refine ⟨polish y,polish_mem _ _ hy,?_⟩
      rw [pow_succ',mul_assoc]
      exact lt_of_le_of_lt (h y (lt_of_lt_of_le hye hle))
        (mul_lt_mul_of_pos_left hye (by norm_num))
  refine ⟨i,(hc i).closure_subset ?_⟩
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (div_pos hε hδ) (by norm_num : (1/2 : ℝ) < 1)
  obtain ⟨y,hy,he'⟩ := step n
  refine ⟨y,hy,?_⟩
  rw [dist_comm,dist_eq_norm]
  exact lt_trans he' ((lt_div_iff₀ hδ).mp hn)
#print axioms relative_descent
