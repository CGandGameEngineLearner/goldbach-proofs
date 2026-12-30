import Reflect149
namespace ResearchSupport.Defs.Ramanujan.C3.PinForm
open GroupModel Field Module Integration Matrix Filter Topology
open scoped Matrix.Norms.Operator
noncomputable section
open Reynolds
variable {m : ℕ} {L : Subgroup (GLPoints m ℂ)}


variable {F : Type} [Field F] {n r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r} (C : PinnedAction D)


open scoped ComplexOrder
namespace CompactLie

theorem both_nonzero (g : GLPoints m ℂ) {X : DoubleMat m} (h : X ≠ 0) : both g X ≠ 0 := by
  intro e
  apply h
  have k := congrArg (both g⁻¹) e
  unfold both at k
  rw [← twins_mul,inv_mul_cancel] at k
  simp [twins,actMatrix] at k
  exact k

theorem rank_reflection (i : SimpleIndex D) {a : Weight r} (hc : CorootOf D.target i.val a)
    (w : Weight r) {X} (hx : X ∈ component C w) (hn : X ≠ 0) :
    ∃ Y ∈ component C (w - pairing w a • i.val), Y ≠ 0 ∧ value Y = value X := by
  let g := rankLift C i Reynolds.reflection
  have hp := pinned_positive (C := C) i
  have hf := (lines C).root i
  have hu := rank_upper C i
  have hv := (integrated C i).choose_spec.2
  have hg : g ∈ neutral B := pair_range (rankLift C i) hu hv (neutral B)
    hp.2.2.2.1 hf.2.2.2.1 ⟨_,rfl⟩
  have ht : X ∈ tri C := by rw [tri_eq];exact Submodule.mem_iSup_of_mem w hx
  have hk := unitary_moves C i _ reflection_unit ht
  rw [map_inv] at hk
  refine ⟨both g⁻¹ X,extract_weight C hk ?_,both_nonzero _ hn,both_value _ _⟩
  refine reflect_both hg ?_ (comp_grade C hx)
  exact fun t => ⟨_,pair_reflects (rankLift C i) hu hv hp hf hc t,
    reflected_character w i.val a t⟩

theorem positive_all : AllPositive C := by
  obtain ⟨H,hh⟩ := community_height D
  intro w
  induction w using (measure (fun x => (H x).natAbs)).wf.induction with
  | h w ih =>
    intro X hx hn
    by_cases k : w = 0 ∨ SimpleWeight D.target D.borel w ∨ SimpleWeight D.target D.borel (-w)
    · exact base_positive C hx hn k
    push Not at k
    obtain ⟨i,a,hc,hl⟩ := intrinsic_descent hh w ((comp_grade C hx).root hn k.1) k.2.1 k.2.2
    obtain ⟨Y,hy,hne,he⟩ := rank_reflection C i hc w hx hn
    rw [← he]
    refine ih _ ?_ Y hy hne
    change (H _).natAbs < (H w).natAbs
    unfold heightLt at hl
    rw [← Int.natCast_natAbs,← Int.natCast_natAbs] at hl
    exact_mod_cast hl

#print axioms positive_all
#print axioms rank_reflection
