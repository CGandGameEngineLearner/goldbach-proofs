import Conjectures.LanglandsBridges.V4SpSplitOrthogonalFrameOrbit.PairCol
import Conjectures.LanglandsBridges.V4SpSplitOrthogonalFrameOrbit.Lift

namespace SFrame
open Matrix
variable {F : Type} [NontriviallyNormedField F] [CompleteSpace F] {m : ℕ}
set_option maxHeartbeats 400000 in
theorem flags (last : Fin m) (c : F) (hm : 2 ≤ m) (hl : ∀ i, i ≤ last) (hc : c ≠ 0)
    (G : Subgroup (H F m)) (hg : ∀ g, g ∈ G ↔ special g) :
    ∃ (N : Subgroup (L F m)) (U : Subgroup G) (p : U →* N),
      (∀ a : L F m, a ∈ N ↔ upper a.val) ∧ IsClosed (N : Set (L F m)) ∧
      (∀ g : G, g ∈ U ↔ flag g.val) ∧ IsClosed (U : Set G) ∧
      let z := fun y : N => Z last c * y.val.val
      Continuous p ∧ Function.Surjective p ∧ Continuous z ∧ Function.Injective z ∧
      (∀ u : U, u.val.val.val * Z last c = z (p u)) ∧
      (∀ g : G, g.val.val * Z last c = Z last c ↔ ∃ u : U, u.val = g ∧ p u = 1) := by
  classical
  let N := unip F m
  let z := fun y : N => Z last c * y.val.val
  have z1 : z 1 = Z last c := by change Z last c * 1 = _; rw [Matrix.mul_one]
  have zi : Function.Injective z := by
    intro a b e
    apply Subtype.ext
    apply Units.ext
    ext i j
    exact ((rightZ last c a.val.val i j).1.symm.trans
      (congrArg (fun M : X F m => M (.inl i) j) e)).trans (rightZ last c b.val.val i j).1
  let U : Subgroup G := {
    carrier := {g : G | ∃ a : N, g.val.val * Z last c = z a}
    one_mem' := ⟨1,by change (1 : Matrix (J m) (J m) F) * Z last c = z 1; rw [z1,Matrix.one_mul]⟩
    mul_mem' := by
      rintro g h ⟨a,ha⟩ ⟨b,hb⟩
      refine ⟨a*b,?_⟩
      change (g.val.val * h.val.val) * Z last c = Z last c * (a.val.val * b.val.val)
      rw [Matrix.mul_assoc,hb]
      unfold z
      rw [← Matrix.mul_assoc,ha]
      exact Matrix.mul_assoc _ _ _
    inv_mem' := by
      rintro g ⟨a,ha⟩
      refine ⟨a⁻¹,?_⟩
      change (g.val⁻¹).val * Z last c = Z last c * (a.val⁻¹).val
      have e := congrArg (fun M : X F m => (g.val⁻¹).val * M * (a.val⁻¹).val) ha
      simp only [z,← Matrix.mul_assoc,Units.inv_mul,Matrix.one_mul] at e
      rw [Matrix.mul_assoc ((g.val⁻¹).val * Z last c),Units.mul_inv,Matrix.mul_one] at e
      exact e.symm }
  have act (u : U) : ∃ a : N, u.val.val.val * Z last c = z a := u.prop
  let p : U →* N := {
    toFun := fun u => (act u).choose
    map_one' := by
      apply zi
      rw [← (act 1).choose_spec,z1]
      exact Matrix.one_mul _
    map_mul' := by
      intro u v
      apply zi
      rw [← (act (u*v)).choose_spec]
      change (u.val.val.val * v.val.val.val) * Z last c =
        Z last c * ((act u).choose.val.val * (act v).choose.val.val)
      have eq (a b : N) (hu : u.val.val.val * Z last c = z a)
          (hv : v.val.val.val * Z last c = z b) :
          (u.val.val.val * v.val.val.val) * Z last c = Z last c * (a.val.val * b.val.val) := by
        rw [Matrix.mul_assoc,hv]
        unfold z
        rw [← Matrix.mul_assoc,hu]
        exact Matrix.mul_assoc _ _ _
      exact eq _ _ (act u).choose_spec (act v).choose_spec }
  have ep (u : U) : u.val.val.val * Z last c = z (p u) := (act u).choose_spec
  have uf (g : G) : g ∈ U ↔ flag g.val := by
    have h := (hg _).mp g.prop
    constructor
    · rintro ⟨a,ha⟩
      exact flagBack last hl c hc g.val h a.val a.prop ha
    intro hf
    obtain ⟨hu,he⟩ := flagParam last hl c g.val h.1 hf
    exact ⟨⟨upUnit _ hu,hu⟩,he⟩
  have cf : Continuous (fun g : G => g.val.val) := Units.continuous_val.comp continuous_subtype_val
  have cp : Continuous (fun u : U => (p u).val.val) := by
    have ct : Continuous (fun u : U => u.val.val.val * Z last c) :=
      (cf.comp continuous_subtype_val).matrix_mul continuous_const
    apply continuous_matrix
    intro i j
    have ce (u : U) : (p u).val.val i j = (u.val.val.val * Z last c) (.inl i) j := by
      rw [ep]; exact (rightZ last c (p u).val.val i j).1.symm
    simp_rw [ce]
    exact ct.matrix_elem _ _
  refine ⟨N,U,p,fun _ => Iff.rfl,closedUpper _ Units.continuous_val,uf,?_,?_,?_,?_,zi,ep,?_⟩
  · have eq : (U : Set G) = {g : G | flag g.val} := Set.ext uf
    rw [eq]
    change IsClosed ({g : G | ∀ i j : Fin m, g.val.val (.inr i) (.inl j) = 0} ∩
      {g : G | upper (A g.val)})
    apply IsClosed.inter
    · simp only [Set.setOf_forall]
      exact isClosed_iInter fun i => isClosed_iInter fun j =>
        isClosed_eq (cf.matrix_elem (.inr i) (.inl j)) continuous_const
    exact closedUpper (fun g : G => A g.val) (continuous_matrix fun i j =>
      cf.matrix_elem (.inl i) (.inl j))
  · apply continuous_induced_rng.mpr
    change Continuous (fun u : U => (p u).val)
    apply Units.continuous_iff.mpr
    refine ⟨cp,?_⟩
    have ci : Continuous (fun u : U => (p u⁻¹).val.val) := cp.comp continuous_inv
    simp_rw [map_inv] at ci
    exact ci
  · intro a
    obtain ⟨g,hs,he⟩ := upLift last hl c a.val a.prop
    let u : U := ⟨⟨g,(hg _).mpr hs⟩,⟨a,he⟩⟩
    exact ⟨u,zi ((ep u).symm.trans he)⟩
  · exact continuous_const.matrix_mul (Units.continuous_val.comp continuous_subtype_val)
  · intro g
    constructor
    · intro h
      let u : U := ⟨g,⟨1,h.trans z1.symm⟩⟩
      exact ⟨u,rfl,zi ((ep u).symm.trans (h.trans z1.symm))⟩
    · rintro ⟨u,rfl,h⟩
      exact (ep u).trans (by rw [h,z1])

end SFrame
