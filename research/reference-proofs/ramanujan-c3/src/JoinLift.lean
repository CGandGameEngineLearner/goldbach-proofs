import BlockLift
namespace ResearchSupport.Defs.Ramanujan.C3
open Module Integration
noncomputable section
variable {W V A : Type} [Group W] [TopologicalSpace W] [Group A] [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] {D : WeilFrame W} {B : DualFrame W V}
  (P : LocalWD D B) (n : ℕ) (ρ : Representation ℂ A V)

theorem lift_all (ss : ρ.IsSemisimpleRepresentation)
    (hb : ∀ L, SimpleBlock ρ L → GoodLift P n L) (L : Submodule ℂ V) (hl : StableAt ρ L) :
    GoodLift P n L := by
  induction L using WellFounded.induction (measure (fun L : Submodule ℂ V => finrank ℂ L)).wf with
  | h L ih =>
    by_cases he : L = ⊥
    · rw [he];exact zero_lift P n
    by_cases hs : SimpleBlock ρ L
    · exact hb L hs
    unfold SimpleBlock at hs
    push Not at hs
    obtain ⟨N,hn,le,ne,hne⟩ := hs hl he
    obtain ⟨R,hr,e⟩ := stable_complement ρ ss N hn
    have de : N ⊔ (R ⊓ L) = L := by
      refine le_antisymm (sup_le le inf_le_right) ?_
      intro x hx
      obtain ⟨a,ha,b,hb',rfl⟩ := Submodule.mem_sup.mp (show x ∈ N ⊔ R by rw [e.sup_eq_top];trivial)
      exact Submodule.mem_sup.mpr ⟨a,ha,b,⟨hb',(L.add_mem_iff_right (le ha)).mp hx⟩,rfl⟩
    have lt : R ⊓ L < L := by
      refine lt_of_le_of_ne inf_le_right (fun h => ne ?_)
      have c : L ≤ R := by nth_rw 1 [← h];exact inf_le_left
      exact bot_unique ((le_inf le_rfl (le.trans c)).trans e.disjoint.le_bot)
    have hN := ih N (Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne le hne)) hn
    have hM := ih (R ⊓ L) (Submodule.finrank_lt_finrank_of_lt lt)
      (fun a x hx => ⟨hr a x hx.1,hl a x hx.2⟩)
    exact de ▸ join_lift P n e inf_le_left hN hM

omit [FiniteDimensional ℂ V] in
theorem global_lift (hn : 2 ≤ n) (hz : P.N^n = 0) (h : GoodLift P n ⊤) :
    ∃ χ : W × SL →* fullGL V, RealizesWD (linearWeil P) D.half P.N χ ∧
      UnitRoots (wdValue χ (D.frob,1)) := by
  obtain ⟨f,hf⟩ := h
  let a : W × SL →* End ℂ V :=
    { toFun := f.act
      map_one' := LinearMap.ext fun x => f.identity x Submodule.mem_top
      map_mul' := fun g h => LinearMap.ext fun x => f.product g h x Submodule.mem_top }
  let χ : W × SL →* fullGL V :=
    { toFun := fun g => ⟨⟨a g,a g⁻¹,by rw [← map_mul,mul_inv_cancel,map_one],
        by rw [← map_mul,inv_mul_cancel,map_one]⟩,Subgroup.mem_top _⟩
      map_one' := Subtype.ext (Units.ext (map_one a))
      map_mul' := fun g h => Subtype.ext (Units.ext (map_mul a g h)) }
  exact ⟨χ,⟨fun w => Subtype.ext (Units.ext (LinearMap.ext fun x =>
    f.diagonal_eq w x Submodule.mem_top)),n,hn,hz,fun t =>
      LinearMap.ext fun x => f.upper_eq t x Submodule.mem_top⟩,
      fun x => hf x Submodule.mem_top⟩
