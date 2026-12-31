
import Conjectures.Langlands.GlobalAutomorphicTraceEndoscopyRankinSelberg.ParabolicEisensteinTheta.Continuation
import Conjectures.Langlands.GlobalAutomorphicTraceEndoscopyRankinSelberg.ParabolicEisensteinTheta.Composition



noncomputable section
namespace LFInfra.ParabolicEisensteinTheta

open Matrix VectorRR
open scoped Classical
namespace Lines
open scoped LFInfra.ParabolicEisensteinTheta.VectorRR.CurveInst LFInfra.ParabolicEisensteinTheta LFInfra.ParabolicEisensteinTheta.VectorRR
variable {X : Curve} {n : ℕ}
set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
def lastBlock (n : ℕ) : Shape (n+2) 2 where
  toFun i := if i = Fin.last (n+1) then 1 else 0
  monotone' i j h := by
    dsimp only
    split
    · next e => rw [le_antisymm (Fin.le_last j) (e ▸ h),ite_eq_left rfl]
    exact Fin.zero_le _

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
def bottom (g : (Mat (n+2) X.F)) : Fin (n+2) → X.F := g.val (Fin.last (n+1))

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem last_iff (g : (Mat (n+2) X.F)) : g ∈ std (lastBlock n) X.F ↔ ∀ j, j ≠ (Fin.last (n+1)) → bottom (X := X) g j = 0 := by
  constructor
  · intro h j a
    exact h (show lastBlock n j < lastBlock n (Fin.last (n+1)) by
      change (if j = (Fin.last (n+1)) then 1 else 0 : Fin 2) < (if (Fin.last (n+1)) = (Fin.last (n+1)) then 1 else 0 : Fin 2)
      rw [ite_eq_right a,ite_eq_left rfl]; decide)
  intro h i j a
  by_cases z : i = (Fin.last (n+1))
  · subst i
    exact h j (fun e => a.ne (congrArg (lastBlock n) e))
  change lastBlock n j < (if i = (Fin.last (n+1)) then 1 else 0 : Fin 2) at a
  rw [ite_eq_right z] at a
  exact (not_lt_of_ge (Fin.zero_le _) a).elim

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem nontrivial_row (g : (Mat (n+2) X.F)) : bottom (X := X) g ≠ 0 := by
  intro h
  have e : (g.val * (g⁻¹).val) (Fin.last (n+1)) (Fin.last (n+1)) = 1 := by rw [← Units.val_mul,mul_inv_cancel]; exact one_apply_eq _
  rw [Matrix.mul_apply,Finset.sum_eq_zero fun i _ => by rw [show g.val (Fin.last (n+1)) i = 0 from congrFun h i,zero_mul]] at e
  exact zero_ne_one e

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
def row (g : (Mat (n+2) X.F)) : Ray X (n+2) := (normalize (X := X) _ (nontrivial_row (X := X) g)).choose_spec.2.choose

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem row_spec (g : (Mat (n+2) X.F)) : ∃ a : X.F, a ≠ 0 ∧ bottom (X := X) g = a • (row (X := X) g).val :=
  let h := normalize (X := X) _ (nontrivial_row (X := X) g)
  ⟨h.choose,h.choose_spec.1,h.choose_spec.2.choose_spec⟩

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem mult_row {x y : (Mat (n+2) X.F)} (a : X.F) (e : bottom (X := X) y = a • bottom (X := X) x)
    (z : (Mat (n+2) X.F)) : bottom (X := X) (y*z) = a • bottom (X := X) (x*z) := by
  funext j
  simp only [bottom,Units.val_mul,Matrix.mul_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [show y.val (Fin.last (n+1)) i = a*x.val (Fin.last (n+1)) i from congrFun e i,mul_assoc]

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem equivalent (x y : (Mat (n+2) X.F)) :
    y*x⁻¹ ∈ std (lastBlock n) X.F ↔ row (X := X) x = row (X := X) y := by
  obtain ⟨a,ha,hx⟩ := row_spec (X := X) x
  obtain ⟨c,hc,hy⟩ := row_spec (X := X) y
  constructor
  · intro m
    let p := y*x⁻¹
    have h : bottom (X := X) y = p.val (Fin.last (n+1)) (Fin.last (n+1)) • bottom (X := X) x := by
      funext j
      have e : p*x = y := inv_mul_cancel_right y x
      change y.val (Fin.last (n+1)) j = p.val (Fin.last (n+1)) (Fin.last (n+1)) * x.val (Fin.last (n+1)) j
      conv_lhs => rw [← e,Units.val_mul,Matrix.mul_apply]
      exact Finset.sum_eq_single_of_mem (Fin.last (n+1)) (Finset.mem_univ _)
        fun i _ ne => by rw [show p.val (Fin.last (n+1)) i = 0 from (last_iff (X := X) p).mp m i ne,zero_mul]
    have nz : p.val (Fin.last (n+1)) (Fin.last (n+1)) ≠ 0 := fun z =>
      nontrivial_row (X := X) y (by rw [h,z,zero_smul])
    rw [hx,smul_smul] at h
    exact (unique (x := row (X := X) x) (y := row (X := X) y) (mul_ne_zero nz ha) hc (h.symm.trans hy)).2
  intro e
  have h : bottom (X := X) y = (c/a) • bottom (X := X) x := by
    rw [hx,e,hy,smul_smul,div_mul_cancel₀ _ ha]
  have t := mult_row (X := X) _ h x⁻¹
  rw [mul_inv_cancel] at t
  apply (last_iff (X := X) _).mpr
  intro j hj
  rw [t,Pi.smul_apply,show bottom (X := X) (1 : (Mat (n+2) X.F)) j = 0 from one_apply_ne (Ne.symm hj),smul_zero]

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
/-- A determinant-one representative, without extracting a field root. -/
theorem complete (x : Ray X (n+2)) :
    ∃ y : Matrix.SpecialLinearGroup (Fin (n+2)) X.F, row (X := X) y.toGL = x := by
  obtain ⟨i,h,_⟩ := x.property
  let σ := Equiv.swap (Fin.last (n+1)) i
  let d : X.F := (Equiv.Perm.sign σ : ℤ)
  let A : Matrix (Fin (n+2)) (Fin (n+2)) X.F := Matrix.of fun s j =>
    if s = (Fin.last (n+1)) then x.val (σ j) else if s = j then (if s = 0 then d else 1) else 0
  have t : A.IsLowerTriangular := by
    intro s j e
    change s < j at e
    have ne : s ≠ (Fin.last (n+1)) := (lt_of_lt_of_le e (Fin.le_last j)).ne
    simp [A,ne,e.ne]
  have diag (s) : A s s = if s = 0 then d else 1 := by
    by_cases a : s = (Fin.last (n+1))
    · simp [A,a,σ,h,Fin.last_pos.ne']
    simp [A,a]
  have u : A.det = d := by
    rw [det_of_isLowerTriangular A t]
    simp only [diag,Finset.prod_ite_eq',Finset.mem_univ,ite_true]
  have det : (A.submatrix id σ).det = 1 := by
    rw [det_permute',u]
    unfold d
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e|e <;> simp [e]
  let y : Matrix.SpecialLinearGroup (Fin (n+2)) X.F := ⟨A.submatrix id σ,det⟩
  have he : bottom (X := X) y.toGL = x.val := by
    funext j
    change A (Fin.last (n+1)) (σ j) = x.val j
    simp [A,σ]
  obtain ⟨a,ha,e⟩ := row_spec (X := X) y.toGL
  exact ⟨y,(unique (x := row (X := X) y.toGL) (y := x) ha one_ne_zero
    (by rw [← e,he,one_smul])).2⟩


variable {H : Type} [Group H]
set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
abbrev Orbits (embedG : H →* Mat (n+2) X.F) := Quotient (QuotientGroup.rightRel ((std (lastBlock n) X.F).comap embedG))

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
def identify (embedG : H →* Mat (n+2) X.F) (h : ∀ y : (Matrix.SpecialLinearGroup (Fin (n+2)) X.F), ∃ w : H, embedG w = y.toGL) : Orbits (X := X) embedG ≃ Ray X (n+2) := by
  have key (g f : H) : (QuotientGroup.rightRel ((std (lastBlock n) X.F).comap embedG)) g f ↔
      row (X := X) (embedG g) = row (X := X) (embedG f) := by
    rw [QuotientGroup.rightRel_apply,Subgroup.mem_comap,map_mul,map_inv,equivalent]
  refine Equiv.ofBijective (Quotient.lift (fun g => row (X := X) (embedG g)) (fun x y => (key x y).mp))
    ⟨?_,?_⟩
  · intro x y
    induction x using Quotient.inductionOn with | _ g =>
    induction y using Quotient.inductionOn with | _ f =>
    exact fun e => Quotient.sound ((key g f).mpr e)
  intro x
  obtain ⟨y,e⟩ := complete x
  obtain ⟨g,m⟩ := h y
  exact ⟨Quotient.mk _ g,(congrArg (row (X := X)) m).trans e⟩

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
def gl : Quotient (QuotientGroup.rightRel (std (lastBlock n) X.F)) ≃ Ray X (n+2) :=
  identify (X := X) (MonoidHom.id (Mat (n+2) X.F)) (fun y => ⟨y.toGL,rfl⟩)

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
def sl : Orbits (X := X) (Matrix.SpecialLinearGroup.toGL : (Matrix.SpecialLinearGroup (Fin (n+2)) X.F) →* (Mat (n+2) X.F)) ≃ Ray X (n+2) :=
  identify (X := X) Matrix.SpecialLinearGroup.toGL (fun y => ⟨y,rfl⟩)

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem last_sizes (m : ℕ) : size (lastBlock m) 0 = m+1 ∧ size (lastBlock m) 1 = 1 := by
  have e : size (lastBlock m) 1 = 1 := by
    refine Fintype.card_eq_one_iff.mpr ⟨⟨Fin.last (m+1),by exact ite_eq_left rfl⟩,?_⟩
    rintro ⟨i,h⟩
    apply Subtype.ext
    change i = Fin.last (m+1)
    by_contra a
    change (if i = Fin.last (m+1) then 1 else 0 : Fin 2) = 1 at h
    rw [ite_eq_right a] at h
    exact (by decide : (0 : Fin 2) ≠ 1) h
  have t := partition (lastBlock m)
  rw [Fin.sum_univ_two,e] at t
  exact ⟨Nat.succ.inj t,e⟩

variable (T : Picard X)
set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem reindex_sum {J : Type} (e : J ≃ Ray X (n+2)) (D : VectorRR.Frame X (n+2))
    {u : ℂ} (h : Cone X (n+2) u) :
    HasSum (fun c => u ^ degree T D (e c)) (eisenstein T D u) :=
  (e.hasSum_iff (f := fun x => u ^ degree T D x)).mpr (disk T D (by omega) h)

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem coset_sum (D : VectorRR.Frame X (n+2)) {u : ℂ} (h : Cone X (n+2) u) :
    HasSum (fun c => u ^ degree T D (gl (X := X) c)) (eisenstein T D u) ∧
    HasSum (fun c => u ^ degree T D (sl (X := X) c)) (eisenstein T D u) :=
  ⟨reindex_sum T gl D h,reindex_sum T sl D h⟩


set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem coset_disk (D : Frame X (n+2)) {u : ℂ} (hu : u ≠ 0) :
    (Summable (fun c => u ^ degree T D (gl (X := X) c)) ↔ ‖(X.q : ℂ)^(n+2)*u‖ < 1) ∧
    (Summable (fun c => u ^ degree T D (sl (X := X) c)) ↔ ‖(X.q : ℂ)^(n+2)*u‖ < 1) := by
  have e := (summable_iff T D (by omega) hu).trans (and_iff_right hu)
  exact ⟨(gl.summable_iff (f := fun x => u ^ degree T D x)).trans e,
    (sl.summable_iff (f := fun x => u ^ degree T D x)).trans e⟩

end Lines

end LFInfra.ParabolicEisensteinTheta
end
