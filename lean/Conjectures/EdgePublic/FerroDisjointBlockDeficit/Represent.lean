import Conjectures.EdgePublic.FerroDisjointBlockDeficit.Inside

noncomputable section
namespace FTOD.EndWindow
open Finset Equiv Equiv.Perm Axis Patch
open scoped Classical

variable {l r : ℕ}

private structure Form (B : Finset (X l)) (n : ℕ) (Y : M l) where
  K : Type
  F : Fintype K
  u : K → Perm (X l)
  c : K → ℝ
  eq : letI := F; Y = ∑ i, c i • FSM.T (u i)
  norm : letI := F; ∑ i, |c i| ≤ 1
  valid : ∀ i, Makes (inner B) n (u i)

private theorem uid : FSM.T (1 : Perm (X l)) = 1 := by
  ext a b
  simp [FSM.T,Matrix.one_apply,eq_comm]

private lemma plain_form (x : X l) (r : ℕ) :
    Nonempty (Form (slide (boxSites r l) x) (reach r) (casimir (slide (boxSites r l) x))) := by
  let B := slide (boxSites r l) x
  let I := ↥B × ↥B × Bool
  let u (i : I) : Perm (X l) := if i.2.2 then swap i.1.val i.2.1.val else 1
  let a (y z : X l) (b : Bool) : ℝ :=
    if b then (if z=y then 0 else 1/2) else ((if z=y then 1 else 0)-1/4)
  let w := ((B.card:ℝ)^2)⁻¹
  refine ⟨⟨I,inferInstance,u,(fun i => w*a i.1 i.2.1 i.2.2),?_,?_,?_⟩⟩
  · change casimir B = _
    rw [casimir,spinK_sum,← B.sum_attach]
    simp_rw [← B.sum_attach (f := fun j => spinPair _ j)]
    simp only [I,Fintype.sum_prod_type,Fintype.sum_bool,univ_eq_attach,u,a,Bool.false_eq_true,
      ite_false,ite_true,uid,spinPair_eq,smul_add,Finset.smul_sum,smul_smul,w]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    split <;> simp [add_comm]
  · change ∑ i : I, |w * a _ _ _| ≤ 1
    simp only [I,Fintype.sum_prod_type,Fintype.sum_bool]
    have hw : 0 ≤ w := by unfold w; positivity
    refine (sum_le_sum (g := fun _ : B => ∑ _ : B, w) fun i _ =>
      sum_le_sum fun j _ => ?_).trans ?_
    · simp only [abs_mul,abs_of_nonneg hw,←mul_add]
      refine mul_le_of_le_one_right hw ?_
      simp only [a,Bool.false_eq_true,ite_false,ite_true]
      split_ifs <;> norm_num
    · simp only [sum_const,nsmul_eq_mul,card_univ,Fintype.card_coe]
      have hp : 0 < (B.card:ℝ) := by
        have hi : (coord (0 : X r) + x : X l) ∈ B := by exact slide_box_mem.mpr ⟨0,rfl⟩
        exact_mod_cast card_pos.mpr ⟨_,hi⟩
      unfold w
      field_simp
      exact le_rfl
  · intro i
    unfold u
    split
    · exact path_between x i.1.property i.2.1.property
    · exact Makes.one _ _

private def Form.append {B : Finset (X l)} {a b : ℕ} {Y Z : M l}
    (f : Form B a Y) (g : Form B b Z) : Form B (a+b) (Y*Z) := by
  letI := f.F
  letI := g.F
  refine ⟨f.K × g.K,inferInstance,(fun i => f.u i.1 * g.u i.2),
    (fun i => f.c i.1 * g.c i.2),?_,?_,fun i => (f.valid i.1).mul (g.valid i.2)⟩
  · refine (congrArg₂ (· * ·) f.eq g.eq).trans ?_
    rw [Fintype.sum_prod_type,Finset.sum_mul]
    simp only [Finset.mul_sum,Matrix.smul_mul,Matrix.mul_smul,smul_smul,FSM.T_mul]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [mul_comm (g.c j)]
  · simp only [Fintype.sum_prod_type,abs_mul,← Finset.mul_sum,← Finset.sum_mul]
    exact (mul_le_of_le_one_right (sum_nonneg fun _ _ => abs_nonneg _) g.norm).trans f.norm

private lemma form_pow (x : X l) (r q : ℕ) :
    Nonempty (Form (slide (boxSites r l) x) (q*reach r) (D (boxSites r l) q x)) := by
  unfold D
  induction q with
  | zero =>
    rw [pow_zero,zero_mul]
    exact ⟨⟨Unit,inferInstance,fun _ => 1,fun _ => 1,by simp [uid],by simp,fun _ => Makes.one _ _⟩⟩
  | succ q ih =>
    rw [pow_succ,Nat.succ_mul]
    exact ⟨(Classical.choice ih).append (Classical.choice (plain_form x r))⟩

theorem expansion_exists {G : Finset (X l)} (ht : Tiling (boxSites r l) G) (q : ℕ) :
    Nonempty (Expansion (boxSites r l) G q 1 (q*reach r)) := by
  let f (j : G) := Classical.choice (form_pow j.val r q)
  let inst (j : G) : Fintype (f j).K := (f j).F
  let e (j : G) : (f j).K ↪ Σ i : G, (f i).K :=
    ⟨fun a => ⟨j,a⟩,by intro a b h;simpa using h⟩
  refine ⟨⟨_,fun j => univ.map (e j), fun _ i => (f i.1).u i.2, fun _ i => (f i.1).c i.2,
    fun j => inner (slide (boxSites r l) j.val),?_,?_,?_,?_,?_,?_⟩⟩
  · intro j a ha
    exact (touch_iff a).mpr (.inl (mem_filter.mp ha).2.1)
  · intro j k hjk
    have h := disjoint_left.mp (ht.separate j.property k.property (by
      intro hh; exact hjk (Subtype.ext hh)))
    apply disjoint_left.mpr
    intro a ha hb
    obtain ⟨hu,hv⟩ := (mem_filter.mp ha).2
    exact ((touch_iff a).mp hb).elim (h hu) (h hv)
  · intro j a ha d hd
    obtain ⟨hu,hv⟩ := (mem_filter.mp ha).2
    rw [touch_iff,not_or] at hd
    show tau l a * tau l d = tau l d * tau l a
    unfold tau FSM.tau
    rw [mul_swap_eq_swap_mul,swap_apply_of_ne_of_ne (show d.1 ≠ a.1 from fun h => hd.1 (h.symm ▸ hu))
      (show d.1 ≠ FSM.tip a from fun h => hd.1 (h.symm ▸ hv)),swap_apply_of_ne_of_ne (show FSM.tip d ≠ a.1 from fun h => hd.2 (h.symm ▸ hu))
        (show FSM.tip d ≠ FSM.tip a from fun h => hd.2 (h.symm ▸ hv))]
  · intro j; rw [sum_map];exact (f j).eq
  · intro j; rw [sum_map];exact (f j).norm
  · intro j i hi
    obtain ⟨a,_,rfl⟩ := mem_map.mp hi
    exact (f j).valid a

end FTOD.EndWindow
