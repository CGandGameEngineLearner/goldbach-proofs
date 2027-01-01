import Conjectures.LanglandsBridges.V4SlAdelicMirabolicGenericity.Good

namespace MG

theorem loc {A V : Type} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
    [AddCommGroup V] [Module ℂ V] {n : ℕ} (π : Representation ℂ (G A n) V)
    (hs : ∀ v : V, ∃ B : Set (Mat A n), IsOpen B ∧ 1 ∈ B ∧
      ∀ u : G A n, N u → u.val ∈ B → π u v = v)
    (j : Fin n) (v : V) (P : V → ℂ) : IsLocallyConstant (fun x => P (π (col j x) v)) := by
  obtain ⟨B,hB,h1,h⟩ := hs v
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro x
  have ho := hB.preimage ((colCont j).comp (show Continuous (fun y => y - x) from
    continuous_id.sub continuous_const))
  apply Filter.Eventually.mono (ho.mem_nhds (show (col j (x-x)).val ∈ B from
    by rw [sub_self,colZero]; exact h1))
  intro y hy
  have e : col j y = col j x * col j (y-x) := by rw [← colAdd,add_sub_cancel]
  rw [e,map_mul,Module.End.mul_apply,h _ (colN _ _) hy]

theorem test {F A V : Type} [Field F] [CommRing A] [Algebra F A]
    [TopologicalSpace A] [IsTopologicalRing A] [AddCommGroup V] [Module ℂ V] {n : ℕ}
    (ψ : A → ℂˣ) (π : Representation ℂ (G A n) V) (e : V →ₗ[ℂ] ℂ)
    (ht : IsLocallyConstant ψ) (ha : ∀ x y, ψ (x+y) = ψ x * ψ y)
    (hj : ∀ x : A, (∀ a : F, ψ (algebraMap F A a * x) = 1) ↔ x ∈ Set.range (algebraMap F A))
    (hs : ∀ v : V, ∃ B : Set (Mat A n), IsOpen B ∧ 1 ∈ B ∧
      ∀ u : G A n, N u → u.val ∈ B → π u v = v)
    (he : ∀ g, Rat F g → ∀ v, e (π g v) = e v)
    (r : ℕ) (v : V) : Good F (fun u => ((ψ (adj r u))⁻¹ : ℂˣ).val * e (π u v)) := by
  classical
  have hz (a : F) : ψ (algebraMap F A a) = 1 := by
    simpa only [map_one,one_mul] using (hj (algebraMap F A a)).mpr ⟨a,rfl⟩ 1
  have h0 : ψ 0 = 1 := by simpa only [map_zero] using hz 0
  have hh (j : Fin n) (i : Fin j.val) (a : A) (h : ψ a = 1) :
      ψ (adj r (root j i a)) = 1 := by
    rw [root,colAdj j _ r (Nat.zero_lt_of_lt i.isLt)]
    split
    · rw [Pi.single_apply]
      split <;> assumption
    · exact h0
  constructor
  · intro j i a x hx
    have hrat : Rat F (root j i (algebraMap F A a)) := by
      have eq : (Pi.single i (algebraMap F A a) : Fin j.val → A) =
          (fun l => algebraMap F A ((Pi.single i a : Fin j.val → F) l)) := by
        funext l
        by_cases h : l = i <;> simp [Pi.single_apply,h]
      rw [root,eq]
      exact colRat _ _ _
    have hn : N (root j i (algebraMap F A a)) := colN _ _
    dsimp only
    rw [map_mul,Module.End.mul_apply,he _ hrat,mulAdj r hn hx,ha,hh _ _ _ (hz a),one_mul]
  · intro j i
    obtain ⟨B,hB,h1,h⟩ := hs v
    let η := fun a : A => (root j i a).val
    have hc : Continuous η := by
      apply (colCont j).comp (show Continuous (fun a : A => Pi.single i a) from ?_)
      apply continuous_pi
      intro l
      by_cases h : l = i <;> simp [Pi.single_apply,h] <;> fun_prop
    have h1' : η 0 ∈ B := by simpa [η,root,colZero] using h1
    refine ⟨η ⁻¹' B ∩ {a | ψ a = 1},(hB.preimage hc).inter (ht.isOpen_fiber _),⟨h1',h0⟩,?_⟩
    intro x hx a ha'
    have hn : N (root j i a) := colN _ _
    dsimp only
    rw [map_mul,Module.End.mul_apply,h _ hn ha'.1,mulAdj r hx hn,ha,hh j i a ha'.2,mul_one]

end MG
