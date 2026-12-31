import Mathlib

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
theorem Conjectures.Liuxiv.V1GrassmannianFlagCoordinates : (∀ (K : Type) [Field K] [Fintype K] (n : ℕ) (S : Finset (Fin n)),
  let V := Fin n → K
  let E := fun k : ℕ => (Submodule.span K
    (Set.range fun i : {i : Fin n // i.val < k} => (Pi.single i.val (1 : K) : V)))
  let cell := {W : Submodule K V // ∀ k : ℕ,
    Module.finrank K ↥(W ⊓ E k) = (S.filter fun i => i.val < k).card}
  let D := {ij : Fin n × Fin n // ij.1 ∈ S ∧ ij.2 ∉ S ∧ ij.2 < ij.1}
  let row := fun (a : D → K) (i : ↥S) (j : Fin n) =>
    if h : i.val ∈ S ∧ j ∉ S ∧ j < i.val then a ⟨(i.val,j), h⟩
    else if i.val = j then (1 : K) else 0
  (∃ e : (D → K) ≃ cell, ∀ a, (e a).val = Submodule.span K (Set.range (row a))) ∧
    Nat.card cell = Fintype.card K ^ Nat.card D) := by
  classical
  intro K _ _ n S V E cell D row
  have mem (k : ℕ) (v : V) : v ∈ E k ↔ ∀ j : Fin n, k ≤ j.val → v j = 0 := by
    constructor
    · intro hv j hj
      induction hv using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨i,rfl⟩ := hx
        have h : j ≠ i.val := by intro h;rw [h] at hj;exact (not_lt_of_ge hj) i.property
        exact Pi.single_eq_of_ne h _
      | zero => rfl
      | add x y _ _ hx hy =>
        change x j + y j = 0
        rw [hx,hy,add_zero]
      | smul c x _ hx =>
        change c * x j = 0
        rw [hx,mul_zero]
    · intro h
      have he : ∑ i : Fin n, v i • (Pi.single i (1 : K) : V) = v := by
        funext j
        simp [V,Finset.sum_apply,Pi.single_apply]
      rw [← he]
      apply Submodule.sum_mem
      intro i _
      by_cases hi : i.val < k
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩)
      · rw [h i (le_of_not_gt hi),zero_smul]
        exact Submodule.zero_mem _
  have htop : E n = ⊤ := top_unique fun v _ => (mem n v).mpr fun j h =>
    ((not_lt_of_ge h) j.isLt).elim
  let R (a : D → K) := Submodule.span K (Set.range (row a))
  have hr (a : D → K) (i : ↥S) (j : ↥S) :
      row a i j.val = (Pi.single i (1 : K) : ↥S → K) j := by
    by_cases h : j = i
    · subst j
      simp [row,i.property]
    · rw [Pi.single_eq_of_ne h]
      have h' : i.val ≠ j.val := fun he => h (Subtype.ext he.symm)
      simp [row,j.property,h']
  have hrec (a : D → K) (v : V) (hv : v ∈ R a) :
      ∑ i : ↥S, v i.val • row a i = v := by
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j,rfl⟩ := hx
      rw [Finset.sum_eq_single j]
      · simp [hr]
      · intro i _ hi
        rw [hr,Pi.single_eq_of_ne hi,zero_smul]
      · simp
    | zero =>
      apply Finset.sum_eq_zero
      exact fun i _ => zero_smul _ _
    | add x y _ _ hx hy =>
      change (∑ i : ↥S, (x i.val + y i.val) • row a i) = x + y
      simp only [add_smul,Finset.sum_add_distrib,hx,hy]
    | smul c x _ hx =>
      change (∑ i : ↥S, (c * x i.val) • row a i) = c • x
      simp only [mul_smul,← Finset.smul_sum,hx]
  have hcell (a : D → K) (k : ℕ) :
      Module.finrank K ↥(R a ⊓ E k) = (S.filter fun i => i.val < k).card := by
    let T := S.filter fun i => i.val < k
    let W := R a ⊓ E k
    let p : W →ₗ[K] (↥T → K) :=
      { toFun := fun x j => x.val j.val
        map_add' := by intros; rfl
        map_smul' := by intros; rfl }
    have hinj : Function.Injective p := by
      intro x y h
      apply Subtype.ext
      rw [← hrec a x.val x.property.1,← hrec a y.val y.property.1]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i.val.val < k
      · have he : x.val i.val = y.val i.val :=
          congrFun h ⟨i.val,Finset.mem_filter.mpr ⟨i.property,hi⟩⟩
        rw [he]
      · rw [(mem _ _).mp x.property.2 _ (le_of_not_gt hi),
            (mem _ _).mp y.property.2 _ (le_of_not_gt hi)]
    have hsur : Function.Surjective p := by
      rw [← LinearMap.range_eq_top]
      apply top_unique
      rw [← (Pi.basisFun K ↥T).span_eq]
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      obtain ⟨hi,hk⟩ := Finset.mem_filter.mp i.property
      let u : ↥S := ⟨i.val,hi⟩
      have hw : row a u ∈ W := by
        refine ⟨Submodule.subset_span ⟨u,rfl⟩,(mem _ _).mpr ?_⟩
        intro j hj
        have h1 : ¬ j < i.val := by omega
        have h2 : i.val ≠ j := by intro e;rw [e] at hk;omega
        simp [row,u,h1,h2]
      refine ⟨⟨_,hw⟩,?_⟩
      funext j
      change row a u j.val = _
      have hj := (Finset.mem_filter.mp j.property).1
      rw [Pi.basisFun_apply]
      by_cases h : j = i
      · subst j
        simp [row,hi,u]
      · rw [Pi.single_eq_of_ne h]
        have h' : i.val ≠ j.val := fun he => h (Subtype.ext he.symm)
        simp [row,hj,u,h']
    exact (LinearEquiv.ofBijective p ⟨hinj,hsur⟩).finrank_eq.trans
      (by rw [Module.finrank_pi,Fintype.card_coe])
  let F : (D → K) → cell := fun a => ⟨R a,hcell a⟩
  have hf : Function.Bijective F := by
    constructor
    · intro a b h
      have e : R a = R b := congrArg Subtype.val h
      have he (i : ↥S) : row a i = row b i := by
        have hm : row a i ∈ R b := e ▸ (show row a i ∈ R a from Submodule.subset_span ⟨i,rfl⟩)
        rw [← hrec b _ hm,Finset.sum_eq_single i]
        · simp [hr]
        · intro j _ hj
          rw [hr,Pi.single_eq_of_ne hj,zero_smul]
        · simp
      funext t
      obtain ⟨⟨i,j⟩,hi,hj,hij⟩ := t
      simpa [row,hi,hj,hij] using congrFun (he ⟨i,hi⟩) j
    · intro W
      have hsup (x : V) (hx : x ∈ W.val) (k : ℕ)
          (h : ∀ i : ↥S, k ≤ i.val.val → x i.val = 0) : x ∈ E k := by
        have step (l : ℕ) (hl : k ≤ l) (he : x ∈ E (l+1)) : x ∈ E l := by
          by_cases hlt : l < n
          · let i : Fin n := ⟨l,hlt⟩
            by_cases hi : i ∈ S
            · apply (mem _ _).mpr
              intro j hj
              by_cases heq : j.val = l
              · rw [show j = i by exact Fin.ext heq]
                exact h ⟨i,hi⟩ hl
              exact (mem _ _).mp he j (by omega)
            have e : S.filter (fun i => i.val < l+1) = S.filter (fun i => i.val < l) := by
              ext j
              simp only [Finset.mem_filter]
              have hne (h : j ∈ S) : j.val ≠ l := fun e => hi ((Fin.ext e : j = i) ▸ h)
              grind
            have eq : W.val ⊓ E l = W.val ⊓ E (l+1) := by
              apply Submodule.eq_of_le_of_finrank_le
              · apply inf_le_inf_left
                intro v hv
                exact (mem _ _).mpr fun j hj => (mem _ _).mp hv j (by omega)
              · rw [W.property,W.property,e]
            exact (show x ∈ W.val ⊓ E l by rw [eq]; exact ⟨hx,he⟩).2
          · exact (mem _ _).mpr fun j hj => by omega
        have hall (l : ℕ) : x ∈ E (k+l) := by
          by_cases hlt : k+l < n
          · have h' (r : ℕ) : x ∈ E (k+l+(n-r)) := by
              induction r with
              | zero => exact (mem _ _).mpr fun j hj => by omega
              | succ r ih =>
                by_cases heq : r < n
                · apply step _ (by omega)
                  rwa [show k+l+(n-(r+1))+1 = k+l+(n-r) by omega]
                · rwa [show k+l+(n-(r+1)) = k+l+(n-r) by omega]
            simpa using h' n
          · exact (mem _ _).mpr fun j hj => by omega
        simpa using hall 0
      let p : W.val →ₗ[K] (↥S → K) :=
        { toFun := fun x j => x.val j.val
          map_add' := by intros; rfl
          map_smul' := by intros; rfl }
      have dim := W.property n
      have e : S.filter (fun i => i.val < n) = S := Finset.filter_true_of_mem fun i _ => i.isLt
      rw [htop,inf_top_eq,e] at dim
      have hinj : Function.Injective p := by
        intro x y h
        have he := hsup (x.val-y.val) (W.val.sub_mem x.property y.property) 0
          (fun i _ => sub_eq_zero.mpr (congrFun h i))
        exact Subtype.ext (sub_eq_zero.mp (funext fun j => (mem _ _).mp he j (Nat.zero_le _)))
      have hsur := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (show Module.finrank K W.val = Module.finrank K (↥S → K) by simp [dim])).mp hinj
      choose x hx using fun i : ↥S => hsur (Pi.single i 1)
      let a := fun t : D => (x ⟨t.val.1,t.property.1⟩).val t.val.2
      have hrow (i : ↥S) : row a i = (x i).val := by
        funext j
        by_cases hj : j ∈ S
        · exact (hr a i ⟨j,hj⟩).trans (congrFun (hx i) ⟨j,hj⟩).symm
        by_cases hlt : j < i.val
        · simp [row,a,hj,hlt,i.property]
        have hne : i.val ≠ j := by intro h; exact hj (h ▸ i.property)
        have hsup' := hsup _ (x i).property (i.val.val+1) (by
          intro l hl
          have h : l ≠ i := by intro he; subst l;omega
          exact (congrFun (hx i) l).trans (Pi.single_eq_of_ne h _))
        have hz := (mem _ _).mp hsup' j (by omega)
        simp [row,hlt,hne,hz]
      refine ⟨a,Subtype.ext ?_⟩
      change R a = W.val
      apply Submodule.eq_of_le_of_finrank_le
      · apply Submodule.span_le.mpr
        rintro _ ⟨i,rfl⟩
        rw [hrow]
        exact (x i).property
      · have h := hcell a n
        rw [htop,inf_top_eq,e] at h
        exact le_of_eq (dim.trans h.symm)
  let e := Equiv.ofBijective F hf
  refine ⟨⟨e,fun _ => rfl⟩,?_⟩
  rw [← Nat.card_congr e,Nat.card_fun,Nat.card_eq_fintype_card (α := K)]
