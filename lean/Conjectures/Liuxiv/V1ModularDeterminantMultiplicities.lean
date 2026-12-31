import Mathlib

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
theorem Conjectures.Liuxiv.V1ModularDeterminantMultiplicities : (∀ (K S I : Type) [Field K] [IsAlgClosed K] [Fintype I]
    (p : ℕ) [Fact p.Prime] [CharP K p] (d : I → ℕ)
    (A : ∀ i, S → Matrix (Fin (d i)) (Fin (d i)) K),
  (∀ i, 0 < d i) →
  (∀ i, Algebra.adjoin K (Set.range (A i)) = ⊤) →
  (∀ i j, i ≠ j → ∀ P : Matrix (Fin (d i)) (Fin (d j)) K,
    (∀ s, A i s * P = P * A j s) → P = 0) →
  ∀ a b : I → ℕ,
    let D := ∑ i, d i ^ 2
    let N := ∑ i, d i * max (a i) (b i)
    let dets := fun (m : I → ℕ) (w : List S) =>
      ∏ i, Matrix.charpolyRev (w.map (A i)).prod ^ m i
    ((∀ w : List S, w.length < D → ∀ e : ℕ, p ^ e ≤ N →
      (dets a w).coeff (p ^ e) = (dets b w).coeff (p ^ e)) ↔ a = b)) := by
  classical
  intro k I0 I _ _ _ p _ _ d A hd gen other' a b D N dets
  let S := I0
  let M := fun i => Matrix (Fin (d i)) (Fin (d i)) k
  let R := fun i (w : List S) => (w.map (A i)).prod
  have irr (i : I) (W : Submodule k (Fin (d i) → k))
      (hw : ∀ w : List S, ∀ v ∈ W, (R i w).mulVec v ∈ W) : W = ⊥ ∨ W = ⊤ := by
    have all (T : M i) : ∀ v ∈ W, T.mulVec v ∈ W := by
      have hT : T ∈ Algebra.adjoin k (Set.range (A i)) := by rw [gen]; trivial
      induction hT using Algebra.adjoin_induction with
      | mem T h => obtain ⟨x,rfl⟩ := h; simpa [R] using hw [x]
      | algebraMap a =>
        intro v hv
        rw [Algebra.algebraMap_eq_smul_one,Matrix.smul_mulVec,Matrix.one_mulVec]
        exact W.smul_mem _ hv
      | add x y _ _ hx hy => intro v hv; rw [Matrix.add_mulVec]; exact W.add_mem (hx _ hv) (hy _ hv)
      | mul x y _ _ hx hy => intro v hv; rw [← Matrix.mulVec_mulVec]; exact hx _ (hy _ hv)
    by_cases h : W = ⊥
    · exact Or.inl h
    obtain ⟨v,hv,ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
    obtain ⟨j,hj⟩ : ∃ j, v j ≠ 0 := by by_contra! hh; exact ne (funext hh)
    right
    apply eq_top_iff.mpr
    intro x _
    let T : M i := Matrix.of fun a b => if b = j then x a / v j else 0
    have e : T.mulVec v = x := by ext; simp [T,Matrix.mulVec,dotProduct,ite_mul,hj]
    exact e ▸ all T v hv
  have scalar (i : I) (T : M i) (ht : ∀ w, T * R i w = R i w * T) : ∃ c : k, T = c • 1 := by
    have ex : T ∈ Set.range (Matrix.scalar (Fin (d i))) := by
      apply Matrix.mem_range_scalar_iff_commute_single'.mpr
      intro a b
      apply Commute.symm
      apply Algebra.commute_of_mem_adjoin_of_forall_mem_commute
        (show Matrix.single a b (1:k) ∈ Algebra.adjoin k (Set.range (A i)) by rw [gen]; trivial)
      rintro _ ⟨x,rfl⟩
      simpa [R,Commute,SemiconjBy] using ht [x]
    obtain ⟨c,h⟩ := ex
    exact ⟨c,h.symm.trans (by ext i j; change _ = c * (1 : Matrix (Fin (d _)) (Fin (d _)) k) i j; simp [Matrix.scalar_apply,Matrix.one_apply,Matrix.diagonal_apply,mul_ite])⟩
  have other (i j) (ne : i ≠ j) (T : Matrix (Fin (d j)) (Fin (d i)) k)
      (ht : ∀ w, T * R i w = R j w * T) : T = 0 :=
    other' j i ne.symm T (fun x => by simpa [R] using (ht [x]).symm)
  have full : Submodule.span k (Set.range
      (fun z : List S => fun i : I => R i z)) = ⊤ := by
    let J := Σ i : I, Fin (d i)
    have off (u v : J) (hne : u ≠ v)
        (A : Matrix (Fin (d v.1)) (Fin (d u.1)) k)
        (ha : ∀ z, A * R u.1 z = R v.1 z * A) : A v.2 u.2 = 0 := by
      rcases u with ⟨i,a⟩
      rcases v with ⟨l,b⟩
      by_cases h : i = l
      · have e : i = l := h
        subst l
        obtain ⟨c,rfl⟩ := scalar i A ha
        have hn : b ≠ a := by
          intro he
          subst b
          exact hne rfl
        change c * (1 : Matrix (Fin (d i)) (Fin (d i)) k) b a = 0
        rw [Matrix.one_apply,if_neg hn,mul_zero]
      rw [other i l h A ha]
      rfl
    let V := fun j : J => Fin (d j.1) → k
    let r := fun z : List S => fun i : I => R i z
    let B := Submodule.span k (Set.range r)
    let one : B := ⟨r [], Submodule.subset_span ⟨[],rfl⟩⟩
    have stable (z : List S) (x) (hb : x ∈ B) : r z * x ∈ B := by
      induction hb using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨w,rfl⟩ := hx
        exact Submodule.subset_span ⟨z++w,funext fun i => by simp [r,R]⟩
      | zero => rw [mul_zero]; exact B.zero_mem
      | add x y _ _ hx hy => rw [mul_add]; exact B.add_mem hx hy
      | smul c x _ hx => rw [mul_smul_comm]; exact B.smul_mem _ hx
    let act (z : List S) (b : B) : B := ⟨_,stable z b.val b.property⟩
    let col (j : J) : B →ₗ[k] V j :=
      { toFun := fun b i => b.val j.1 i j.2
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have co (j : J) : col j one = Pi.single j.2 1 := by
      funext u
      change (1 : Matrix (Fin (d j.1)) (Fin (d j.1)) k) u j.2 = _
      rw [Matrix.one_apply,Pi.single_apply]
    have ca (z : List S) (b : B) (j : J) :
        col j (act z b) = (R j.1 z).mulVec (col j b) := rfl
    let proj (T : Finset J) : B →ₗ[k] (∀ t : T, V t.val) := LinearMap.pi fun t => col t.val
    have onto (T : Finset J) : Function.Surjective (proj T) := by
      induction T using Finset.induction_on with
      | empty =>
        intro y
        exact ⟨0,funext (fun i => (Finset.notMem_empty _ i.property).elim)⟩
      | @insert j T hj ih =>
        let W := (LinearMap.ker (proj T)).map (col j)
        have hW : W = ⊥ ∨ W = ⊤ := by
          apply irr j.1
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
          have comm (t : T) (z : List S) :
              LinearMap.toMatrix' (block t) * R t.val.1 z =
              R j.1 z * LinearMap.toMatrix' (block t) := by
            apply Matrix.toLin'.injective
            rw [Matrix.toLin'_mul,Matrix.toLin'_mul,Matrix.toLin'_toMatrix']
            apply LinearMap.ext
            intro v
            let u : ∀ a : T, V a.val := Pi.single t v
            have h : proj T (act z (g u)) = Pi.single t ((R t.val.1 z).mulVec v) := by
              funext a
              change col a.val (act z (g u)) = _
              have he : col a.val (g u) = u a := congrFun (inv u) a
              rw [ca,he]
              by_cases e : a = t
              · subst a
                simp [u]
              simp [u,e]
            change f (Pi.single t ((R t.val.1 z).mulVec v)) = (R j.1 z).mulVec (f u)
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
  let word := fun w : List S => fun i : I => R i w
  let W := fun n : ℕ => Submodule.span k {x : ∀ i, M i | ∃ w : List S, w.length < n ∧ x = word w}
  have mono : Monotone W := by
    intro i j hij
    apply Submodule.span_mono
    rintro _ ⟨v,hv,rfl⟩
    exact ⟨v,lt_of_lt_of_le hv hij,rfl⟩
  have bound : W D = ⊤ := by
    have dim : Module.finrank k (∀ i, M i) = D := by
      simp [M,Module.finrank_pi_fintype,Module.finrank_matrix,D,sq]
    obtain ⟨l,hl,h⟩ : ∃ l ≤ D, W l = W (l+1) := by
      by_contra! h
      have aux (l : ℕ) (hl : l ≤ D+1) : l ≤ Module.finrank k (W l) := by
        induction l with
        | zero => exact Nat.zero_le _
        | succ l ih =>
          have le := mono (Nat.le_succ l)
          have lt : Module.finrank k (W l) < Module.finrank k (W (l+1)) :=
            lt_of_le_of_ne (Submodule.finrank_mono le) fun e => h l (by omega)
              (Submodule.eq_of_le_of_finrank_eq le e)
          exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (by omega)) lt)
      have t := (aux (D+1) le_rfl).trans (W (D+1)).finrank_le
      omega
    have mem (v : List S) : word v ∈ W l := by
      induction v with
      | nil => rw [h]; exact Submodule.subset_span ⟨[],by simp,rfl⟩
      | cons s v ih =>
        have e (v : List S) : word (s::v) = word [s] * word v := by ext i; simp [word,R]
        rw [e,h]
        generalize hx : word v = x at ih ⊢
        clear hx
        induction ih using Submodule.span_induction with
        | mem x h =>
          obtain ⟨w,hw,rfl⟩ := h
          exact Submodule.subset_span ⟨s::w,by simpa using hw,(e w).symm⟩
        | zero => simp
        | add x y hx hy a b => rw [mul_add]; exact (W _).add_mem a b
        | smul c x hx a => rw [mul_smul_comm]; exact (W _).smul_mem _ a
    apply eq_top_iff.mpr
    rw [← full]
    apply Submodule.span_le.mpr
    rintro _ ⟨w,rfl⟩
    exact mono hl (mem w)
  have sep (x y : I → ℕ) (he : ∀ w : List S, w.length < D →
      (∑ i, (x i : k) * Matrix.trace (R i w)) = ∑ i, (y i : k) * Matrix.trace (R i w)) :
      ∀ i, (x i : k) = y i := by
    have all (X : ∀ i, M i) :
        (∑ i, (x i : k) * Matrix.trace (X i)) = ∑ i, (y i : k) * Matrix.trace (X i) := by
      have H : X ∈ W D := by rw [bound]; exact Submodule.mem_top
      induction H using Submodule.span_induction with
      | mem z hz => obtain ⟨w,h,rfl⟩ := hz; exact he _ h
      | zero => simp
      | add z t _ _ h g =>
        simp only [M,Pi.add_apply,Matrix.trace_add,mul_add,Finset.sum_add_distrib] at h g ⊢
        rw [h,g]
      | smul c z _ h =>
        simp only [M,Pi.smul_apply,Matrix.trace_smul,smul_eq_mul,mul_left_comm (x _ : k) c,
          mul_left_comm (y _ : k) c,← Finset.mul_sum] at h ⊢
        rw [h]
    intro i
    let j : Fin (d i) := ⟨0,hd i⟩
    have v := all (Pi.single i (Matrix.single j j 1))
    rw [Finset.sum_eq_single i,Finset.sum_eq_single i] at v
    · simpa using v
    all_goals first | (intro l _ hn; rw [Pi.single_eq_of_ne hn]; simp) | simp
  have form (v : I → ℕ) (w : List S) : (dets v w).coeff 0 = 1 ∧
      (dets v w).coeff 1 = -(∑ i, (v i : k) * Matrix.trace (R i w)) := by
    have pw (i) (l : ℕ) : ((R i w).charpolyRev ^ l).coeff 0 = 1 ∧
        ((R i w).charpolyRev ^ l).coeff 1 = -((l:k) * Matrix.trace (R i w)) := by
      have h0 : (R i w).charpolyRev.coeff 0 = 1 := by rw [Polynomial.coeff_zero_eq_eval_zero]; simp
      induction l with
      | zero => simp [Polynomial.coeff_one]
      | succ l ih =>
        rw [pow_succ,Polynomial.mul_coeff_zero,Polynomial.mul_coeff_one,h0,ih.1,ih.2,
          Matrix.coeff_charpolyRev_eq_neg_trace,Nat.cast_succ]
        constructor <;> ring
    suffices ∀ t : Finset I, (∏ i ∈ t, (R i w).charpolyRev ^ v i).coeff 0 = 1 ∧
        (∏ i ∈ t, (R i w).charpolyRev ^ v i).coeff 1 =
          -(∑ i ∈ t, (v i : k) * Matrix.trace (R i w)) from this _
    intro t
    induction t using Finset.induction_on with
    | empty => simp [Polynomial.coeff_one]
    | @insert i t hi ih =>
      rw [Finset.prod_insert hi,Finset.sum_insert hi,Polynomial.mul_coeff_zero,
        Polynomial.mul_coeff_one,(pw i _).1,(pw i _).2,ih.1,ih.2]
      constructor <;> ring
  constructor
  · intro hyp
    have hp := (Fact.out : p.Prime)
    have bd (i : I) : max (a i) (b i) ≤ N := by
      apply le_trans _ (Finset.single_le_sum (f := fun i => d i * max (a i) (b i))
        (fun i _ => Nat.zero_le _) (Finset.mem_univ i))
      exact Nat.le_mul_of_pos_left _ (hd i)
    have congruent (e : ℕ) : ∀ i, Nat.ModEq (p^e) (a i) (b i) := by
      induction e with
      | zero => intro i; simp [Nat.ModEq,Nat.mod_one]
      | succ e ih =>
        by_cases he : p^e ≤ N
        · let c := fun i => a i % p^e
          let x := fun i => a i / p^e
          let y := fun i => b i / p^e
          have ax (i) : a i = c i + p^e * x i := (Nat.mod_add_div _ _).symm
          have by' (i) : b i = c i + p^e * y i := by
            dsimp only [c,y]
            rw [show a i % p^e = b i % p^e from ih i,Nat.mod_add_div]
          have hxy : ∀ i, (x i : k) = y i := by
            apply sep
            intro w hw
            have split (u v : I → ℕ) (hu : ∀ i, u i = c i + p^e * v i) :
                dets u w = dets c w * dets v w ^ (p^e) := by
              dsimp only [dets]
              rw [← Finset.prod_pow,← Finset.prod_mul_distrib]
              apply Finset.prod_congr rfl
              intro i _
              rw [hu,pow_add,mul_comm (p^e),pow_mul]
            obtain ⟨Z,hz⟩ := Polynomial.X_dvd_iff.mpr
              (show (dets x w - dets y w).coeff 0 = 0 by rw [Polynomial.coeff_sub,(form _ _).1,(form _ _).1,sub_self])
            have diff : dets a w - dets b w =
                Polynomial.X ^ (p^e) * (dets c w * Z ^ (p^e)) := by
              rw [split a x ax,split b y by',← mul_sub,← sub_pow_char_pow,hz,mul_pow]
              ring
            have hc : (dets a w - dets b w).coeff (p^e) = 0 := by
              rw [Polynomial.coeff_sub,hyp w hw e he,sub_self]
            rw [diff,Polynomial.coeff_X_pow_mul',if_pos le_rfl,tsub_self,Polynomial.mul_coeff_zero,
              (form _ _).1,one_mul,Polynomial.coeff_zero_eq_eval_zero,Polynomial.eval_pow] at hc
            have h1 := congrArg (fun P : Polynomial k => P.coeff 1) hz
            simp only [Polynomial.coeff_sub,(form x w).2,(form y w).2,Polynomial.coeff_X_mul,
              Polynomial.coeff_zero_eq_eval_zero,eq_zero_of_pow_eq_zero hc] at h1
            exact neg_injective (sub_eq_zero.mp h1)
          intro i
          rw [ax i,by' i,pow_succ]
          exact ((CharP.natCast_eq_natCast k p).mp (hxy i)).mul_left' (p^e) |>.add_left _
        intro i
        rw [(ih i).eq_of_lt_of_lt (lt_of_le_of_lt (le_trans (le_max_left _ _) (bd i)) (not_le.mp he))
          (lt_of_le_of_lt (le_trans (le_max_right _ _) (bd i)) (not_le.mp he))]
    obtain ⟨e,he⟩ := pow_unbounded_of_one_lt N hp.one_lt
    funext i
    exact (congruent e i).eq_of_lt_of_lt ((le_max_left _ _).trans (bd i) |>.trans_lt he)
      ((le_max_right _ _).trans (bd i) |>.trans_lt he)
  rintro rfl w _ e _
  rfl
