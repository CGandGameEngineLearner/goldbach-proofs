import Mathlib

theorem Conjectures.LanglandsBridges.V225Part2IrreducibleTraceSeparation : (by
  classical
  exact
    ∀ (k Z I : Type) [Field k] [CharZero k] [IsAlgClosed k] [Group Z]
      (d : I → ℕ) (R : ∀ i, Z →* Matrix (Fin (d i)) (Fin (d i)) k),
      let M := fun i => Matrix (Fin (d i)) (Fin (d i)) k
      let independent := ∀ (s : Finset I) (A : ∀ i, M i),
        (∀ z : Z, ∑ i ∈ s, Matrix.trace (R i z * A i) = 0) → ∀ i ∈ s, A i = 0

      (∀ i, 0 < d i) →
      (∀ i, ∀ W : Submodule k (Fin (d i) → k),
        (∀ z, ∀ v ∈ W, (R i z).mulVec v ∈ W) → W = ⊥ ∨ W = ⊤) →
      (∀ i, ∀ T : M i, (∀ z, T * R i z = R i z * T) → ∃ c : k, T = c • (1 : M i)) →
      (∀ i j, i ≠ j → ∀ T : Matrix (Fin (d j)) (Fin (d i)) k,
        (∀ z, T * R i z = R j z * T) → T = 0) →
      (∀ s : Finset I,
        Submodule.span k (Set.range (fun z : Z => fun i : ↥s => R i.val z)) = ⊤) ∧
      independent) := by
  classical
  intro k Z I _ _ _ _ d R M independent hd irr scalar other
  have full (s : Finset I) : Submodule.span k (Set.range
      (fun z : Z => fun i : s => R i.val z)) = ⊤ := by
    let J := Σ i : s, Fin (d i.val)
    have off (u v : J) (hne : u ≠ v)
        (A : Matrix (Fin (d v.1.val)) (Fin (d u.1.val)) k)
        (ha : ∀ z, A * R u.1.val z = R v.1.val z * A) : A v.2 u.2 = 0 := by
      rcases u with ⟨i,a⟩
      rcases v with ⟨l,b⟩
      by_cases h : i.val = l.val
      · have e : i = l := Subtype.ext h
        subst l
        obtain ⟨c,rfl⟩ := scalar i.val A ha
        have hn : b ≠ a := by
          intro he
          subst b
          exact hne rfl
        change c * (1 : Matrix (Fin (d i.val)) (Fin (d i.val)) k) b a = 0
        rw [Matrix.one_apply,if_neg hn,mul_zero]
      rw [other i.val l.val h A ha]
      rfl
    let V := fun j : J => Fin (d j.1.val) → k
    let r := fun z : Z => fun i : s => R i.val z
    let B := Submodule.span k (Set.range r)
    let one : B := ⟨r 1, Submodule.subset_span ⟨1,rfl⟩⟩
    have stable (z : Z) (x) (hb : x ∈ B) : r z * x ∈ B := by
      induction hb using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨w,rfl⟩ := hx
        exact Submodule.subset_span ⟨z*w,funext fun i => map_mul (R i.val) z w⟩
      | zero => rw [mul_zero]; exact B.zero_mem
      | add x y _ _ hx hy => rw [mul_add]; exact B.add_mem hx hy
      | smul c x _ hx => rw [mul_smul_comm]; exact B.smul_mem _ hx
    let act (z : Z) (b : B) : B := ⟨_,stable z b.val b.property⟩
    let col (j : J) : B →ₗ[k] V j :=
      { toFun := fun b i => b.val j.1 i j.2
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have co (j : J) : col j one = Pi.single j.2 1 := by
      funext u
      change R j.1.val 1 u j.2 = _
      rw [map_one,Matrix.one_apply,Pi.single_apply]
    have ca (z : Z) (b : B) (j : J) :
        col j (act z b) = (R j.1.val z).mulVec (col j b) := rfl
    let proj (T : Finset J) : B →ₗ[k] (∀ t : T, V t.val) := LinearMap.pi fun t => col t.val
    have onto (T : Finset J) : Function.Surjective (proj T) := by
      induction T using Finset.induction_on with
      | empty =>
        intro y
        exact ⟨0,funext (fun i => (Finset.notMem_empty _ i.property).elim)⟩
      | @insert j T hj ih =>
        let W := (LinearMap.ker (proj T)).map (col j)
        have hW : W = ⊥ ∨ W = ⊤ := by
          apply irr j.1.val
          rintro z v ⟨b,hb,rfl⟩
          refine ⟨act z b,LinearMap.mem_ker.mpr ?_,ca z b j⟩
          funext t
          have h : col t.val b = 0 := congrFun (LinearMap.mem_ker.mp hb) t
          change col t.val (act z b) = 0
          rw [ca,h,Matrix.mulVec_zero]
        rcases hW with hw | hw
        · obtain ⟨g,hg⟩ := (proj T).exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr ih)
          let f := (col j).comp g
          have inv (u : ∀ t : T, V t.val) : proj T (g u) = u := DFunLike.congr_fun hg u
          have fac (b : B) : f (proj T b) = col j b := by
            have h : col j (g (proj T b) - b) ∈ W :=
              ⟨_,LinearMap.mem_ker.mpr (by rw [map_sub,inv,sub_self]),rfl⟩
            rw [hw,Submodule.mem_bot,map_sub] at h
            exact sub_eq_zero.mp h
          let block (t : T) := f.comp (LinearMap.single k (fun u : T => V u.val) t)
          have comm (t : T) (z : Z) :
              LinearMap.toMatrix' (block t) * R t.val.1.val z =
              R j.1.val z * LinearMap.toMatrix' (block t) := by
            apply Matrix.toLin'.injective
            rw [Matrix.toLin'_mul,Matrix.toLin'_mul,Matrix.toLin'_toMatrix']
            apply LinearMap.ext
            intro v
            let u : ∀ a : T, V a.val := Pi.single t v
            have h : proj T (act z (g u)) = Pi.single t ((R t.val.1.val z).mulVec v) := by
              funext a
              change col a.val (act z (g u)) = _
              have he : col a.val (g u) = u a := congrFun (inv u) a
              rw [ca,he]
              by_cases e : a = t
              · subst a
                simp [u]
              simp [u,e]
            change f (Pi.single t ((R t.val.1.val z).mulVec v)) = (R j.1.val z).mulVec (f u)
            rw [← h,fac,ca]
            rfl
          have vanish (t : T) : block t (col t.val one) j.2 = 0 := by
            have hne : t.val ≠ j := fun h => hj (h ▸ t.property)
            rw [co]
            change LinearMap.toMatrix' (block t) j.2 t.val.2 = 0
            exact off t.val j hne _ (comm t)
          have e := congrFun (fac one) j.2
          rw [← LinearMap.sum_single_apply (fun t : T => V t.val) (proj T one),map_sum,Finset.sum_apply,co] at e
          have hzero : (∑ t : T, f (Pi.single t (proj T one t)) j.2) = 0 :=
            Finset.sum_eq_zero (fun t _ => vanish t)
          rw [hzero,Pi.single_eq_same] at e
          exact (zero_ne_one e).elim
        · intro y
          let incl : T → ↥(insert j T) := fun t => ⟨t.val,Finset.mem_insert_of_mem t.property⟩
          let jj : ↥(insert j T) := ⟨j,Finset.mem_insert_self _ _⟩
          obtain ⟨b,hb⟩ := ih (fun t => y (incl t))
          have hh : y jj - col j b ∈ W := by rw [hw]; exact Submodule.mem_top
          obtain ⟨a,ha,e⟩ := hh
          refine ⟨a+b,?_⟩
          funext t
          rcases t with ⟨t,ht⟩
          change col t (a+b) = _
          rw [map_add]
          rcases Finset.mem_insert.mp ht with rfl | h
          · rw [e,sub_add_cancel]
          have h₁ : col t a = 0 := congrFun (LinearMap.mem_ker.mp ha) ⟨t,h⟩
          rw [h₁,zero_add]
          exact congrFun hb ⟨t,h⟩
    apply eq_top_iff.mpr
    intro x _
    obtain ⟨b,hb⟩ := onto Finset.univ (fun t u => x t.val.1 u t.val.2)
    have e : b.val = x := by
      funext i
      apply Matrix.ext
      intro a j
      exact congrFun (congrFun hb ⟨⟨i,j⟩,Finset.mem_univ _⟩) a
    exact e ▸ b.property
  refine ⟨full,?_⟩
  intro s A hs i hi
  let F := fun b : (∀ i : s, Matrix (Fin (d i.val)) (Fin (d i.val)) k) => ∑ j : s, Matrix.trace (b j * A j.val)
  have all (b : ∀ i : s, Matrix (Fin (d i.val)) (Fin (d i.val)) k) : F b = 0 := by
    have hb : b ∈ Submodule.span k (Set.range (fun z : Z => fun i : s => R i.val z)) := by
      rw [full]
      exact Submodule.mem_top
    induction hb using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨z,rfl⟩ := hx
      exact
        ((Finset.sum_attach s (fun j => Matrix.trace (R j z * A j))).trans (hs z))
    | zero => simp [F]
    | add x y _ _ hx hy =>
      simp only [F,M,Pi.add_apply,add_mul,Matrix.trace_add,Finset.sum_add_distrib] at hx hy ⊢
      rw [hx,hy,add_zero]
    | smul c x _ hx =>
      simp only [F,M,Pi.smul_apply,smul_mul_assoc,Matrix.trace_smul,← Finset.smul_sum] at hx ⊢
      rw [hx,smul_zero]
  apply Matrix.ext_iff_trace_mul_left.mpr
  intro x
  let j : s := ⟨i,hi⟩
  have hz := all (Pi.single j x)
  dsimp only [F] at hz
  rw [Finset.sum_eq_single j] at hz
  · rw [Pi.single_eq_same] at hz
    simpa using hz
  · intro l _ hn
    rw [Pi.single_eq_of_ne hn]
    simp
  · simp
