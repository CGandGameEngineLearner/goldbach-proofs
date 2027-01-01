import Mathlib
open MeasureTheory Matrix Topology
set_option maxHeartbeats 3600000 in

theorem Conjectures.LanglandsBridges.V4ThetaSplitFrameBasicWhittakerKernel : (by
  classical
  exact
    ∀ (F : Type) [Field F] [TopologicalSpace F] [IsTopologicalRing F] [T2Space F]
      (O : Subring F) (ψ : F → ℂ) (m : ℕ) (last : Fin m)
      (N : Type) [Group N] [TopologicalSpace N] [IsTopologicalGroup N]
      [T2Space N] [LocallyCompactSpace N] [SecondCountableTopology N]
      [MeasurableSpace N] [BorelSpace N]
      (μ : MeasureTheory.Measure N) [MeasureTheory.Measure.IsHaarMeasure μ]
      (u : N →* Matrix (Fin m) (Fin m) F),
    let I := Fin m
    let J := I ⊕ I
    let Z : Matrix J I F := Matrix.of fun a j => Sum.elim
      (fun i => if i = j then 1 else 0)
      (fun i => if i = last ∧ j = last then 1 else 0) a
    let phase := fun y : N => ∑ i : I, ∑ j : I,
      if i.val + 1 = j.val then u y i j else 0
    let lattice := fun M : Matrix J I F => ∀ i j, M i j ∈ O
    let diag := fun t : I → Fˣ => Matrix.diagonal (Sum.elim
      (fun i => (t i : F)) (fun i => ((t i)⁻¹ : Fˣ).val))
    let basic := fun (M : Matrix J I F) (y : N) =>
      if lattice (M * u y) then ψ (-(phase y)) else 0
    let sharp := fun M => ∫ y, basic M y ∂μ
    IsCompact (O : Set F) → IsOpen (O : Set F) →
    Continuous ψ → ψ 0 = 1 → (∀ x y, ψ (x + y) = ψ x * ψ y) →
    (∀ x, (∀ t ∈ O, ψ (x * t) = 1) ↔ x ∈ O) →
    (∀ i : I, i ≤ last) → Topology.IsClosedEmbedding u →
    (∀ y i, u y i i = 1) → (∀ y i j, j < i → u y i j = 0) →
    (∀ i j : I, i.val + 1 = j.val → ∀ a : F, ∃ y, u y = 1 + Matrix.single i j a) →
    μ {y | ∀ i j, u y i j ∈ O} = 1 →
    ∀ (k : (Matrix J J F)ˣ) (t : I → Fˣ) (n : N),
      (∀ i j, k.val i j ∈ O ∧ (k⁻¹).val i j ∈ O) →
      let M := k.val * diag t * Z * u n
      IsCompact {y | lattice (M * u y)} ∧
      MeasureTheory.Integrable (basic M) μ ∧
      (∀ b : N, sharp (M * u b) = ψ (phase b) * sharp M) ∧
      sharp M = (if ∀ i, (t i : F) ∈ O ∧ ((t i)⁻¹ : Fˣ).val ∈ O then ψ (phase n) else 0) ∧
      (sharp M ≠ 0 ↔ ∀ i, (t i : F) ∈ O ∧ ((t i)⁻¹ : Fˣ).val ∈ O)) := by
  classical
  intro F _ _ _ _ O ψ m last N _ _ _ _ _ _ _ _ μ _ u I J Z phase lattice diag basic sharp co oo cp p0 pa prim lastle cu du tu root norm k t n hk M
  have phe (a b : N) : phase (a*b) = phase a + phase b := by
    simp only [phase,map_mul,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split
    · rename_i hj
      have ne : i ≠ j := by intro h;subst j;exact Nat.succ_ne_self _ hj
      rw [Matrix.mul_apply,← Finset.add_sum_erase _ _ (Finset.mem_univ i),Finset.sum_eq_single j]
      · rw [du,du,one_mul,mul_one,add_comm]
      · intro r hi h
        have ri := (Finset.mem_erase.mp hi).1
        by_cases e : r < i
        · rw [tu a _ _ e,zero_mul]
        have jr : j < r := by
          change j.val < r.val
          rw [← hj]
          exact lt_of_le_of_ne (Nat.succ_le_of_lt (lt_of_le_of_ne (le_of_not_gt e) (fun h => ri.symm (Fin.ext h)))) (by rw [hj];exact fun eq => h (Fin.ext eq.symm))
        rw [tu b _ _ jr,mul_zero]
      · simp [ne.symm]
    simp
  have pn (a) : ψ (-a) * ψ a = 1 := by rw [← pa,neg_add_cancel,p0]
  have nz (a) : ψ a ≠ 0 := right_ne_zero_of_mul_eq_one (pn a)
  have sh (D : Matrix J I F) (a : N) : sharp (D * u a) = ψ (phase a) * sharp D := by
    have e : basic (D * u a) = fun y => ψ (phase a) * basic D (a*y) := by
      funext y
      simp only [basic,map_mul,Matrix.mul_assoc,phe]
      split
      · rw [← pa,show phase a + -(phase a + phase y) = -phase y by ring]
      simp
    unfold sharp
    rw [e,integral_const_mul,integral_mul_left_eq_self]
  let D := k.val * diag t * Z
  have pure (y : N) : lattice (D * u y) ↔
      (∀ i j, (t i : F)*u y i j ∈ O) ∧ ((t last)⁻¹ : Fˣ).val ∈ O := by
    have lm (X : Matrix J J F) (h : ∀ i j, X i j ∈ O) (A : Matrix J I F) (ha : lattice A) :
        lattice (X*A) := by
      intro i j
      rw [Matrix.mul_apply]
      exact O.sum_mem (fun r _ => O.mul_mem (h _ _) (ha _ _))
    have top (i j : I) : (diag t * Z * u y) (Sum.inl i) j = (t i : F)*u y i j := by
      rw [Matrix.mul_assoc,diagonal_mul,Matrix.mul_apply]
      simp [Z,ite_mul]
    have low (i j : I) : (diag t * Z * u y) (Sum.inr i) j =
        if i = last ∧ j = last then ((t last)⁻¹ : Fˣ).val else 0 := by
      rw [Matrix.mul_assoc,diagonal_mul,Matrix.mul_apply]
      by_cases h : i = last
      · subst i
        by_cases e : j = last
        · subst j;simp [Z,ite_mul,du]
        simp [Z,ite_mul,tu y last j (lt_of_le_of_ne (lastle _) e),e]
      simp [Z,h]
    have eq : D * u y = k.val * (diag t * Z * u y) := by simp only [D,Matrix.mul_assoc]
    rw [eq]
    constructor
    · intro h
      have hh := lm _ (fun i j => (hk i j).2) _ h
      rw [← Matrix.mul_assoc,← Units.val_mul,inv_mul_cancel,Units.val_one,Matrix.one_mul] at hh
      exact ⟨fun i j => top i j ▸ hh _ _,by simpa [low] using hh (Sum.inr last) last⟩
    rintro ⟨h,e⟩
    apply lm _ (fun i j => (hk i j).1)
    rintro (i|i) j
    · rw [top];exact h _ _
    rw [low];split;exact e;exact O.zero_mem
  have cmp : IsCompact {y | lattice (M * u y)} := by
    by_cases e : ((t last)⁻¹ : Fˣ).val ∈ O
    · let A := fun i : I => (fun z => ((t i)⁻¹ : Fˣ).val * z) '' (O : Set F)
      have ac (i) : IsCompact (A i) := co.image (by fun_prop)
      have mc : IsCompact {X : Matrix I I F | ∀ i j, X i j ∈ A i} := by
        exact isCompact_pi_infinite (X := fun _ : I => I → F) (s := fun i => {x | ∀ j, x j ∈ A i})
          (fun i => isCompact_pi_infinite (X := fun _ : I => F) (s := fun _ => A i) fun _ => ac i)
      have h := (Homeomorph.mulLeft n).isClosedEmbedding.isCompact_preimage (cu.isCompact_preimage mc)
      convert h using 1
      ext y
      change lattice (D * u n * u y) ↔ ∀ i j, u (n*y) i j ∈ A i
      rw [Matrix.mul_assoc,← map_mul,pure,and_iff_left e]
      refine forall_congr' fun i => forall_congr' fun j => ?_
      constructor
      · intro p
        exact ⟨_,p,by dsimp only;rw [← mul_assoc,← Units.val_mul,inv_mul_cancel,Units.val_one,one_mul]⟩
      rintro ⟨z,hz,hz'⟩
      rw [← hz',← mul_assoc,← Units.val_mul,mul_inv_cancel,Units.val_one,one_mul]
      exact hz
    have h : {y | lattice (M * u y)} = ∅ := by
      ext y
      change lattice (D * u n * u y) ↔ False
      rw [Matrix.mul_assoc,← map_mul,pure]
      exact iff_false_intro fun h => e h.2
    rw [h];exact isCompact_empty
  have ig : Integrable (basic M) μ := by
    have pc : Continuous phase := by
      have ent (i j : I) : Continuous fun y => u y i j :=
        (continuous_apply j).comp ((continuous_apply i).comp cu.continuous)
      unfold phase
      exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => by
        by_cases h : i.val+1=j.val <;> simp only [h,ite_true,ite_false]
        · exact ent _ _
        exact continuous_const
    rw [show basic M = {y | lattice (M*u y)}.indicator (fun y => ψ (-(phase y))) by
      funext y;simp only [basic,Set.indicator,Set.mem_setOf_eq]]
    exact ((cp.comp pc.neg).continuousOn.integrableOn_compact cmp).integrable_indicator cmp.measurableSet
  have oneψ (a) (ha : a ∈ O) : ψ a = 1 := by
    simpa using (prim 1).mpr O.one_mem a ha
  have values (h : ∀ i, (t i : F) ∈ O ∧ ((t i)⁻¹ : Fˣ).val ∈ O) : sharp D = 1 := by
    have eq : basic D = {y | ∀ i j, u y i j ∈ O}.indicator (fun _ => (1:ℂ)) := by
      funext y
      have test : lattice (D*u y) ↔ ∀ i j, u y i j ∈ O := by
        rw [pure,and_iff_left (h last).2]
        refine forall_congr' fun i => forall_congr' fun j => ?_
        refine ⟨fun ht => ?_,O.mul_mem (h i).1⟩
        have := O.mul_mem (h i).2 ht
        rwa [← mul_assoc,← Units.val_mul,inv_mul_cancel,Units.val_one,one_mul] at this
      simp only [basic,test,Set.indicator,Set.mem_setOf_eq]
      split
      · rename_i hy
        apply oneψ
        apply O.neg_mem
        apply O.sum_mem
        intro i _
        apply O.sum_mem
        intro j _
        split;exact hy i j;exact O.zero_mem
      rfl
    have ms : MeasurableSet {y | ∀ i j, u y i j ∈ O} := by
      simp only [Set.setOf_forall]
      exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
        (co.isClosed.preimage ((continuous_apply j).comp ((continuous_apply i).comp cu.continuous))).measurableSet
    unfold sharp
    rw [eq,integral_indicator_const _ ms]
    simp [Measure.real,norm]
  have detect (nd : sharp D ≠ 0) : ∀ i, (t i : F) ∈ O ∧ ((t i)⁻¹ : Fˣ).val ∈ O := by
    obtain ⟨v,hv⟩ : ∃ v, lattice (D*u v) := by
      by_contra! h
      apply nd
      have e : basic D = 0 := by funext y;simp [basic,h]
      simp [sharp,e]
    have h := (pure v).mp hv
    have p (i) : (t i : F) ∈ O := by simpa [du] using h.1 i i
    have adj (i j : I) (ij : i.val+1=j.val) :
        (((t i)⁻¹ : Fˣ).val * (t j : F)) ∈ O := by
      apply (prim _).mp
      intro b hb
      let a := ((t i)⁻¹ : Fˣ).val * (t j : F) * b
      obtain ⟨w,hw⟩ := root i j ij a
      have step (y) : lattice (D*u (w*y)) ↔ lattice (D*u y) := by
        rw [pure,pure]
        rw [map_mul,hw,Matrix.add_mul,Matrix.one_mul]
        have off (r s : I) (e : r ≠ i) :
            (u y + single i j a * u y) r s = u y r s := by
          rw [Matrix.add_apply,single_mul_apply_of_ne _ _ _ _ _ e,add_zero]
        have ne : j ≠ i := by rintro rfl;exact Nat.succ_ne_self _ ij
        have on' (s) : (t i:F)*(u y + single i j a * u y) i s =
            (t i:F)*u y i s + b*((t j:F)*u y j s) := by
          rw [Matrix.add_apply,single_mul_apply_same,mul_add]
          unfold a
          rw [← mul_assoc (t i:F),← mul_assoc (t i:F),← mul_assoc (t i:F),← Units.val_mul,mul_inv_cancel,Units.val_one,one_mul]
          ring
        constructor
        · rintro ⟨hm,hl⟩
          refine ⟨?_,hl⟩
          intro r s
          by_cases e : r = i
          · subst r
            have hj := hm j s
            rw [off _ _ ne] at hj
            have hi := hm i s
            rw [on'] at hi
            simpa using O.sub_mem hi (O.mul_mem hb hj)
          rw [← off _ _ e]
          exact hm _ _
        rintro ⟨hm,hl⟩
        refine ⟨?_,hl⟩
        intro r s
        by_cases e : r = i
        · subst r
          rw [on']
          exact O.add_mem (hm _ _) (O.mul_mem hb (hm _ _))
        rw [off _ _ e]
        exact hm _ _
      have same : basic (D*u w) = basic D := by
        funext y
        unfold basic
        rw [Matrix.mul_assoc,← map_mul]
        simp only [step]
      have he := sh D w
      unfold sharp at he
      rw [same] at he
      have pw : phase w = a := by
        simp only [phase,hw,Matrix.add_apply,Matrix.one_apply,Matrix.single_apply]
        rw [Finset.sum_eq_single i]
        · rw [Finset.sum_eq_single j]
          · simp [ij,show i ≠ j by rintro rfl;exact Nat.succ_ne_self _ ij]
          · intro l _ hL
            split
            · rename_i e;exact False.elim (hL (Fin.ext (e.symm.trans ij)))
            rfl
          simp
        · intro l _ hl
          apply Finset.sum_eq_zero
          intro r _
          split
          · rename_i e
            simp [hl.symm,show l ≠ r by rintro rfl;exact Nat.succ_ne_self _ e]
          rfl
        simp
      rw [pw] at he
      exact mul_right_cancel₀ nd (he.symm.trans (one_mul _).symm)
    intro i
    refine ⟨p i,?_⟩
    have hi : ∀ d : ℕ, ∀ j : I, last.val - j.val = d → ((t j)⁻¹ : Fˣ).val ∈ O := by
      intro d
      induction d with
      | zero =>
        intro j e
        have : last.val ≤ j.val := Nat.sub_eq_zero_iff_le.mp e
        rw [show j=last from le_antisymm (lastle _) this]
        exact h.2
      | succ d ih =>
        intro j e
        let l : Fin m := ⟨j.val+1,by have := last.isLt;omega⟩
        have he : last.val-l.val=d := by dsimp [l];omega
        have hh := O.mul_mem (adj j l rfl) (ih l he)
        rwa [mul_assoc,← Units.val_mul,mul_inv_cancel,Units.val_one,mul_one] at hh
    exact hi _ _ rfl
  let Q := ∀ i, (t i : F) ∈ O ∧ ((t i)⁻¹ : Fˣ).val ∈ O
  have ev : sharp M = if Q then ψ (phase n) else 0 := by
    change sharp (D*u n) = _
    rw [sh]
    split
    · rename_i h;rw [values h,mul_one]
    rename_i h;rw [not_ne_iff.mp (mt detect h),mul_zero]
  refine ⟨cmp,ig,sh M,ev,?_⟩
  rw [ev];split
  · exact iff_of_true (nz _) (by assumption)
  rename_i h
  exact iff_of_false (by simp) h
