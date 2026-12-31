-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.MaassForms.Classes.Hull.HilbertFunctions

noncomputable section
namespace Maass.Product
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology Function
open Hull

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {ι ι' : Type} {V : Product Ω ι} {X Y : Sys Ω} {N A N' A' : Ω.Sub Unit} {a b : ι → ℝ} {i j : ι} {Λ Λ' c t : ℝ}
  {T : Frame Ω (V.curve i).G (V.curve i).P}

theorem Hull.Γ_sup_const {B : Ω.Sub Unit} (m : T ∈ V.frames i) (x : V.field A) (y : V.fieldOn {i}ᶜ B) (d : Indep A B) (o : On T.sitesᶜ A) (o' : On T.sitesᶜ B) :
    (V.var i).Γ T (A ⊔ B) = T.K 0 ⊓ ((V.var i).Γ T A ⊔ B) := by
  obtain ⟨R, _, c, -, _, _, _⟩ := d.exists_countable
  obtain ⟨Q, q, _, -, z, e, -⟩ := exists_section (M := ⊤) (Class.top _) (Hull.field_of_fieldOn y) (c.union T.countable) (by apart) (by apart)
  have le (A : Ω.Sub Unit) : (V.var i).Γ T A ≤ T.K 0 := by simpa using (V.var i).Γ_le T A
  have b : B ⊓ T.K 0 ≤ (V.var i).Γ T (A ⊔ B) := by simpa [Γ_const m y o'] using (V.var i).Γ_mono T (le_sup_right (a := A) (b := B))
  rw [inf_comm, sup_inf_assoc_of_le _ (le A)]
  refine le_antisymm ?_ (sup_le (by gcongr; simp) b)
  have k : (V.var i).Γ T (A ⊔ B) ⊓ Q ≤ (V.var i).Γ T A := by
    have := kernel_inf_sup (S := R) (N := ⊤) (A := A) (M := Q) (B := B) (by apart) (by apart) (by apart) (by apart)
    rw [← Γ_inf_const m (by inside) (by inside) (by apart) (by apart)]; gcongr
    rw [inf_comm Q B, z] at this; order
  have t : T.K 0 = B ⊓ T.K 0 ⊔ Q ⊓ T.K 0 := by rw [← Indep.sup_inf (by apart) (by apart), ← inf_top_eq B, e, top_inf_eq]
  rw [← inf_of_le_right ((le (A ⊔ B)).trans_eq t), sup_inf_assoc_of_le _ b]; order

theorem Hull.exists_off (X : Sys Ω) (T : Frame Ω (V.curve i).G (V.curve i).P) : ∃ N A, On T.sitesᶜ N ∧ On T.sitesᶜ A ∧ sys N A = X :=
  let ⟨N, A, _, _, d, n, a, e⟩ := X.exists_off T.countable; ⟨N, A, On.compl n d, On.compl a d, e⟩

theorem Hull.excess_kernel_inf_sections (m : T ∈ V.frames i) (n : V.const N) (x : V.field A) (o : On T.sitesᶜ N) (o' : On T.sitesᶜ A) :
    exc (T.K 0 ⊓ N) ((V.var i).Γ T A) = T.unit * (max T.width 0 * rk N - (V.var i).h0 (N ⊓ A) T.width) := by
  rw [mul_sub, ← (V.var i).rk_Γ (V.frames_subset i m) (dom (by inside) (by apart)), Γ_inf m (by inside) x o o', Γ_const m (by inside) o,
    Lin.Sub.pow_unit, excess_eq_rank_sub_rank_inf₂, inf_comm N, Indep.rk_inf (by apart), rk_frame, mul_assoc]

@[simp] theorem size_push (X : Sys Ω) : ((V.var i).push T X).size = T.unit * max T.width 0 * X.size := by
  obtain ⟨N, A, o, o', rfl⟩ := exists_off X T
  rw [Curve.Var.push_sys _ o o', Sys.size_sys, Sys.size_sys, Indep.rk_inf (by apart), rk_frame]

theorem le_rank_push (m : T ∈ V.frames i) (x : X.Over V.const V.field) : T.unit * T.width * X.rank ≤ ((V.var i).push T X).rank := by
  obtain ⟨N, A, o, o', rfl⟩ := exists_off X T
  obtain ⟨n, x, -⟩ := Sys.over_sys.1 x
  have := T.unit_pos; have := exc_nonneg N A
  rw [Curve.Var.push_sys _ o o', Sys.rank_sys, Sys.rank_sys, excess_kernel_inf_sections m n x o o']
  grw [Hull.h0_le (by inside), ← mul_sub, ← excess_eq_rank_sub_rank_inf₂, mul_assoc, ← le_max_left]

variable [Fintype ι]

theorem hilbert_sys (n : V.const N) (x : V.field A) (a) : V.hilbert (sys N A) a = V.hilbertOn .univ N A a / exc N A := by
  classical
  have key (l : List ι) (d : l.Nodup) N' A' (e : l.foldr (fun i => (V.var i).push (V.frame i (a i))) (sys N A) = sys N' A') : V.const N' ∧ V.field A' ∧
      ∀ s, Disjoint s l.toFinset → V.hilbertOn s N' A' a = (∏ i ∈ l.toFinset, (V.frame i (a i)).unit) * V.hilbertOn (s ∪ l.toFinset) N A a := by
    induction l generalizing N' A' with
    | nil => obtain ⟨g, rfl, rfl⟩ := sys_eq_iff.1 e; simp [n, x, hilbertOn_perm]
    | cons i l ih =>
      rw [List.foldr_cons] at e
      obtain ⟨M, B, o, o', f⟩ := exists_off (l.foldr (fun i => (V.var i).push (V.frame i (a i))) (sys N A)) (V.frame i (a i))
      obtain ⟨c, y, h⟩ := ih d.of_cons M B f.symm
      rw [← f, Curve.Var.push_sys _ o o'] at e
      obtain ⟨g, rfl, rfl⟩ := sys_eq_iff.1 e
      have m := V.frame_mem i (a i)
      refine ⟨V.const.perm_mem g (by inside), V.field.perm_mem g (by inside), fun s k => ?_⟩
      rw [List.toFinset_cons, Finset.disjoint_insert_right] at k
      rw [hilbertOn_perm (by inside) (by inside), List.toFinset_cons, Finset.prod_insert (by simpa using d.notMem), Finset.union_insert, ← Finset.insert_union,
        mul_assoc, ← h _ (by simp [d.notMem, k]), hilbertOn_insert c y k.1 m (by simp) o o', mul_div_cancel₀ _ (Frame.unit_pos _).ne']
  rw [hilbert, Sys.rank, ← hilbertOn_empty (V := V) _ _ a, (key _ (Finset.nodup_toList _) _ _ (Sys.sys_source _).symm).2.2 ∅ (by simp), mul_comm]
  simp [mul_div_mul_right _ _ (Finset.prod_pos fun i _ => (V.frame i (a i)).unit_pos).ne']

theorem rank_mul_hilbert (n : V.const N) (x : V.field A) (a) : exc N A * V.hilbert (sys N A) a = V.hilbertOn .univ N A a := by
  rw [hilbert_sys n x]; exact mul_div_cancel_of_imp' fun h => hilbertOn_of_le (excess_eq_zero₂.1 h)

theorem hull_sys (n : V.const N) (x : V.field A) (l : 0 ≤ Λ) (a) : V.hull (sys N A) a Λ = V.hullOn .univ N A a Λ / exc N A := by
  obtain ⟨g, e, f⟩ := Sys.exists_perm N A
  rw [hull, ← hullOn_perm n l g, ← Sys.rank_sys N A]
  simp only [div_eq_mul_inv, ← Real.iInf_mul_of_nonneg (inv_nonneg.2 (Sys.rank_nonneg _))]; congr 1
  rw [Sys.rank, e, f]
  replace n := V.const.perm_mem g n; replace x := V.field.perm_mem g x
  generalize perm g N = N, perm g A = A at n x ⊢
  have h (B : {B : Ω.Sub Unit // V.field B}) := rank_mul_hilbert n (Class.sup _ x B.2) a
  simp only [Sys.rank_sys, h]
  have low (B : {B : Ω.Sub Unit // V.field B}) : V.hullOn .univ N A a Λ ≤ V.hilbertOn .univ N (A ⊔ B) a + Λ * (exc N A - exc N (A ⊔ B)) := by
    have := Hulls.excess_inf_eq_add₂ N (A ⊔ B) A
    rw [inf_of_le_right le_sup_left] at this
    rw [this, add_sub_cancel_left]; exact hullOn_le' n l (by simpa using Class.sup _ x B.2)
  have : Nonempty {B : Ω.Sub Unit // V.field B} := ⟨A, x⟩
  refine le_antisymm (le_hullOn' n l fun B y le => ciInf_le_of_le ⟨_, Set.forall_mem_range.2 low⟩ ⟨B, by inside⟩ ?_) (le_ciInf low)
  rw [Hulls.exc_sup_eq_sub_of_le le, sub_sub_cancel]
  exact add_le_add_left (hilbertOn_mono n (by inside) n (by inside) le_rfl (by order)) _

theorem Hull.exists_rep {F : SubField Ω} (x : X.Over V.const F) : ∃ N A, sys N A = X ∧ V.const N ∧ F A ∧ 0 < exc N A :=
  ⟨_, _, X.sys_source, x.source, x.kernel, x.pos⟩

theorem hilbert_one (p : 0 ≤ a) : V.hilbert 1 a = ∏ i, a i := by
  simp [Sys.one_def, hilbert_sys (Class.top _) (Class.bot _), hilbertOn_eq (Class.top _) (Class.bot _), room_eq p]

theorem hull_nonneg (x : X.Over V.const V.field) (l : 0 ≤ Λ) : 0 ≤ V.hull X a Λ := by
  obtain ⟨N, A, rfl, n, x, q⟩ := exists_rep x
  rw [hull_sys n x l]; exact div_nonneg (hullOn_nonneg n l) q.le

theorem price_hull_le_parameter (x : X.Over V.const V.field) (l : 0 ≤ Λ) : V.hull X a Λ ≤ Λ := by
  obtain ⟨N, A, rfl, n, x, q⟩ := exists_rep x
  rw [hull_sys n x l, div_le_iff₀ q]; exact price_hullOn_le_mul_excess n l

theorem hull_le_hilbert (x : X.Over V.const V.field) (l : 0 ≤ Λ) : V.hull X a Λ ≤ V.hilbert X a := by
  obtain ⟨N, A, rfl, n, x, q⟩ := exists_rep x
  grw [hull_sys n x l, hilbert_sys n x, hullOn_le_hilbertOn n l (by simpa)]

theorem hull_eq_zero (x : X.Over V.const V.field) (l : 0 ≤ Λ) (z : a i ≤ 0) : V.hull X a Λ = 0 := by
  refine ((hull_le_hilbert x l).trans ?_).antisymm (hull_nonneg x l)
  obtain ⟨N, A, rfl, n, x, q⟩ := exists_rep x
  rw [hilbert_sys n x, hilbertOn_eq n x, room, Finset.prod_eq_zero (Finset.mem_univ i) (max_eq_right z), div_le_iff₀ q]; simp [sectionRankOn_nonneg]

theorem hull_one (p : 0 ≤ a) (l : 0 ≤ Λ) : V.hull 1 a Λ = min (∏ i, a i) Λ := by
  refine (le_min ((hull_le_hilbert .one l).trans (hilbert_one p).le) (price_hull_le_parameter .one l)).antisymm ?_
  rw [Sys.one_def, hull_sys (Class.top _) (Class.bot _) l, show exc (⊤ : Ω.Sub Unit) ⊥ = 1 by simp, div_one]
  refine le_hullOn fun B y => ?_
  have := rk_nonneg B; have := exc_nonneg ⊤ B
  grw [← le_hilbertOn (Class.top _) (by inside), room_eq p, excess_bot₂]
  nlinarith [min_le_left (∏ i, a i) Λ, min_le_right (∏ i, a i) Λ, show exc ⊤ B = 1 - rk B by simp [excess_eq_rank_sub_rank_inf₂]]

theorem hull_mono (x : X.Over V.const V.field) (l : 0 ≤ Λ) (h : a ≤ b) (h' : Λ ≤ Λ') : V.hull X a Λ ≤ V.hull X b Λ' := by
  obtain ⟨N, A, rfl, n, x, q⟩ := exists_rep x
  grw [hull_sys n x l, hull_sys n x (l.trans h'), hullOn_mono n l n le_rfl h h']

theorem hull_mul_le (x : X.Over V.const V.field) (p : 0 ≤ a) (l : 0 ≤ Λ) (h : 1 ≤ b) :
    V.hull X (b * a) ((∏ i, b i) * Λ) ≤ (∏ i, b i) * V.hull X a Λ := by
  obtain ⟨N, A, rfl, n, x, q⟩ := exists_rep x
  grw [hull_sys n x l, hull_sys n x (mul_nonneg (Finset.prod_nonneg fun i _ => zero_le_one.trans (h i)) l),
    hullOn_le_prod (a := b * a) (b := a) n l h fun _ => le_rfl, mul_div_assoc]

end Maass.Product
