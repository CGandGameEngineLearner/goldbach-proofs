import Build145
namespace ResearchSupport.Defs.Ramanujan.C3.Specialization
open GroupModel Matrix
noncomputable section
variable {K L : Type} [Field K] [Field L] [Algebra K L] {n r : ℕ}
  {A : Subalgebra K L} (f : A →ₐ[K] K)

open MvPolynomial
variable {u : K → GLPoints n K} {w : L → GLPoints n L}
theorem eval_up [Infinite K] {σ : Type} (q : MvPolynomial σ K)
    (v : K → σ → K) (g : L → σ → L)
    (hg : ∀ i, (fun z => g z i) ∈ line L)
    (he : ∀ x, g (algebraMap K L x) = (algebraMap K L) ∘ v x)
    (hq : ∀ x, eval (v x) q = x) :
    ∀ x, eval (g x) (MvPolynomial.map (algebraMap K L) q) = x := by
  intro x
  rw [eval_map]
  have h := mv_mem (line L) (algebraMap K L) q g hg
  have e : (fun z => eval₂ (algebraMap K L) (g z) q) = (fun z => z) := by
    apply line_eq (K := K) h ident
    intro y
    rw [he,← eval₂_comp,hq]
  exact congrFun e x

theorem inverse_up [Infinite K] (hw : Extended u w) (q : MvPolynomial (Fin n × Fin n) K)
    (hq : ∀ x, eval (fun i => (u x).val i.1 i.2) q = x) :
    ∀ x, eval (fun i => (w x).val i.1 i.2) (MvPolynomial.map (algebraMap K L) q) = x := by
  apply eval_up q (fun y i => (u y).val i.1 i.2) _ (fun i => hw.1 i.1 i.2) _ hq
  intro y
  dsimp only
  rw [hw.2.1]
  rfl

theorem slots_reg (hw : Extended u w) (s : MatrixSlot n) :
    (fun x => entriesInv (w x) s) ∈ line L := by
  have hi (x : L) : (w x)⁻¹ = w (-x) := by
    apply inv_eq_of_mul_eq_one_right
    rw [← hw.2.2.2,add_neg_cancel,hw.2.2.1]
  unfold entriesInv
  split
  · exact hw.1 _ _
  simp only [hi]
  exact substitute _ (line L) hw.1 (fun x => -x) ((line L).neg_mem ident) _ _

#print axioms inverse_up
#print axioms slots_reg

variable {F : Type} [Field F]
theorem cut_up [Infinite K] (hw : Extended u w) (e : F →+* K) (q : Reg n F)
    (h : ∀ x, eval₂ e (entriesInv (u x)) q = 0) (x : L) :
    eval₂ ((algebraMap K L).comp e) (entriesInv (w x)) q = 0 := by
  have hr := mv_mem (line L) ((algebraMap K L).comp e) q (fun z => entriesInv (w z)) (slots_reg hw)
  refine congrFun (line_eq (K := K) hr (const_mem _ 0) ?_) x
  intro y
  rw [hw.2.1]
  have he : entriesInv (extendGL L (u y)) = fun s => algebraMap K L (entriesInv (u y) s) := by
    funext s
    unfold entriesInv
    rw [← map_inv]
    split <;> rfl
  rw [he,← hom_eval₂,h,map_zero]

#print axioms cut_up
