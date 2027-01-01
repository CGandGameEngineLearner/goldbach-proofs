import Mathlib

theorem Conjectures.LanglandsBridges.V4GeomKoszulFibreReturn : (by
  classical
  exact
    ∀ (k : Type) [Field k] [CharZero k] (n m : ℕ),
    let R := MvPolynomial (Fin n) k
    let V := (Fin n ⊕ Fin m) → R
    let W := Fin m → k
    let E := ExteriorAlgebra R V
    let L := ExteriorAlgebra k W
    let ev : R →+* k := MvPolynomial.eval (fun _ : Fin n => (0 : k))
    ∀ (a : Fin m → Fin n → R),
    let eqLinear := fun v : V => ∑ i : Fin n, (MvPolynomial.X i : R) *
      (v (Sum.inl i) + ∑ j : Fin m, a j i * v (Sum.inr j))
    let red := fun v : V => fun j : Fin m => ev (v (Sum.inr j))
    let liftGen := fun w : W => (Sum.elim
      (fun i : Fin n => -(∑ j : Fin m, a j i * (MvPolynomial.C (w j) : R)))
      (fun j : Fin m => (MvPolynomial.C (w j) : R)) : V)
    ∃ (d : Module.End R E) (r : E →ₐ[k] L) (s : L →ₐ[k] E),
      d 1 = 0 ∧ d * d = 0 ∧
      (∀ (v : V) (z : E), d (ExteriorAlgebra.ι R v * z) =
        eqLinear v • z - ExteriorAlgebra.ι R v * d z) ∧
      (∀ b : R, r (algebraMap R E b) = algebraMap k L (ev b)) ∧
      (∀ v : V, r (ExteriorAlgebra.ι R v) = ExteriorAlgebra.ι k (red v)) ∧
      (∀ w : W, s (ExteriorAlgebra.ι k w) = ExteriorAlgebra.ι R (liftGen w)) ∧
      (∀ z : L, d (s z) = 0 ∧ r (s z) = z) ∧
      (∀ x : E, r (d x) = 0) ∧
      (∀ x : E, d x = 0 → ∃ y : E, x - s (r x) = d y) ∧
      ∀ F : E →ₐ[k] E, (∀ x : E, d (F x) = F (d x)) →
        (∀ v : V, ∃ u : V, F (ExteriorAlgebra.ι R v) = ExteriorAlgebra.ι R u) →
        ∃! A : W →ₗ[k] W, ∀ x : E, d x = 0 →
          r (F x) = ExteriorAlgebra.map A (r x)) := by
  classical
  set_option maxHeartbeats 0 in
    intro k _ _ n m R V W E L ev a eqLinear red liftGen
    let X : Fin n → R := MvPolynomial.X
    let J : V →ₗ[R] E := ExteriorAlgebra.ι R
    let H : W →ₗ[k] L := ExteriorAlgebra.ι k
    let t := fun (v : V) (i : Fin n) => v (.inl i) + ∑ j, a j i * v (.inr j)
    have ta (v u : V) (i : Fin n) : t (v+u) i = t v i + t u i := by
      simp [V,t,mul_add,Finset.sum_add_distrib]; ring
    have ts (b : R) (v : V) (i : Fin n) : t (b • v) i = b * t v i := by
      simp [V,t,mul_add,Finset.mul_sum,mul_left_comm]
    let l : V →ₗ[R] R :=
      { toFun := eqLinear
        map_add' := by
          intro v u
          change (∑ i, X i * t (v+u) i) = (∑ i, X i * t v i) + ∑ i, X i * t u i
          simp [ta,mul_add,Finset.sum_add_distrib]
        map_smul' := by
          intro b v
          change (∑ i, X i * t (b • v) i) = b * ∑ i, X i * t v i
          simp [ts,Finset.mul_sum,mul_left_comm] }
    let d : Module.End R E := CliffordAlgebra.contractLeft (Q := 0) l
    have d1 : d 1 = 0 := CliffordAlgebra.contractLeft_one 0 l
    have dd : d * d = 0 := LinearMap.ext fun x => CliffordAlgebra.contractLeft_contractLeft l x
    have dj (v : V) (x : E) : d (J v * x) = l v • x - J v * d x :=
      CliffordAlgebra.contractLeft_ι_mul l v x
    have ind {P : E → Prop} (h₁ : ∀ b : R, P (algebraMap R E b))
        (ha : ∀ x y, P x → P y → P (x+y)) (hj : ∀ x v, P x → P (J v * x)) :
        ∀ x, P x := CliffordAlgebra.left_induction 0 h₁ ha hj
    have cancel (i : Fin n) : Function.Injective (fun x : E => X i • x) :=
      by
        letI := LinearOrder.lift' (Fintype.equivFin (Fin n ⊕ Fin m)) (Fintype.equivFin _).injective
        let := Module.Free.of_basis (Module.Basis.ExteriorAlgebra (Pi.basisFun R (Fin n ⊕ Fin m)))
        exact smul_right_injective _ (MvPolynomial.X_ne_zero i)
    let C : k →+* R := MvPolynomial.C
    have build (A : Type) [Ring A] [Algebra k A] (ρ : R →+* A)
        (hc : ∀ b x, ρ b * x = x * ρ b) (hk : ∀ b, ρ (C b) = algebraMap k A b)
        (g : V → A) (ga : ∀ v u, g (v+u) = g v + g u)
        (gs : ∀ b : R, ∀ v, g (b • v) = ρ b * g v) (gz : ∀ v, g v * g v = 0) :
        ∃ p : E →ₐ[k] A, (∀ b, p (algebraMap R E b) = ρ b) ∧ ∀ v, p (J v) = g v := by
      letI := ρ.toAlgebra' hc
      let f : V →ₗ[R] A := { toFun := g, map_add' := ga, map_smul' := fun b v => (gs b v).trans (Algebra.smul_def b (g v)).symm }
      let h : E →ₐ[R] A := ExteriorAlgebra.lift R ⟨f,gz⟩
      have e (b : R) : h (algebraMap R E b) = ρ b := h.commutes b
      let p : E →ₐ[k] A :=
        { h.toRingHom with
          commutes' := fun b => (congrArg h (IsScalarTower.algebraMap_apply k R E b)).trans
            ((e (C b)).trans (hk b)) }
      exact ⟨p,e,fun v => ExteriorAlgebra.lift_ι_apply R f gz v⟩
    obtain ⟨r,rb,rj⟩ := build L ((algebraMap k L).comp ev)
      (fun b x => Algebra.commutes (ev b) x)
      (fun b => by change algebraMap k L (ev (C b)) = _; rw [show ev (C b) = b from MvPolynomial.eval_C b]) (fun v => H (red v))
      (fun v u => by rw [← map_add]; congr 1; funext j; simp [red,V,W,Pi.add_apply])
      (fun b v => by
        change H _ = algebraMap k L (ev b) * _
        rw [← Algebra.smul_def,← map_smul]
        congr 1; funext j; simp [red,V,W])
      (fun v => ExteriorAlgebra.ι_sq_zero _)
    let g : W →ₗ[k] E :=
      { toFun := fun w => J (liftGen w)
        map_add' := by
          intro w z
          rw [← map_add]
          congr 1
          funext i
          cases i <;> simp [liftGen,V,W,mul_add,Finset.sum_add_distrib,add_comm]
        map_smul' := by
          intro b w
          change J _ = b • J _
          rw [← IsScalarTower.algebraMap_smul R b (J (liftGen w)),← map_smul]
          congr 1
          funext i
          cases i <;> simp [V,W,liftGen,R,MvPolynomial.algebraMap_eq,Finset.mul_sum,mul_left_comm] }
    have gz (w : W) : g w * g w = 0 := ExteriorAlgebra.ι_sq_zero _
    let s : L →ₐ[k] E := ExteriorAlgebra.lift k ⟨g,gz⟩
    have sj (w : W) : s (H w) = J (liftGen w) := ExteriorAlgebra.lift_ι_apply k g gz w
    have lv (v : V) : l v = ∑ i, X i * t v i := rfl
    have dc (b : R) : d (algebraMap R E b) = 0 := by
      rw [Algebra.algebraMap_eq_smul_one,map_smul,d1,smul_zero]
    have rs (z : L) : d (s z) = 0 ∧ r (s z) = z := by
      induction z using CliffordAlgebra.left_induction (0 : QuadraticForm k W) with
      | algebraMap b => rw [s.commutes,r.commutes,IsScalarTower.algebraMap_apply k R E,dc]; exact ⟨rfl,rfl⟩
      | add x y hx hy => simp [map_add,hx,hy]
      | ι_mul x w h =>
        change d (s (H w * x)) = 0 ∧ r (s (H w * x)) = H w * x
        have he : l (liftGen w) = 0 := by simp [lv,t,liftGen]
        have hr : red (liftGen w) = w := by
          funext j
          exact MvPolynomial.eval_C _
        rw [map_mul,sj,dj,he,h.1,map_mul,rj,hr,h.2]
        simp
    have rd (x : E) : r (d x) = 0 := by
      induction x using ind with
      | h₁ b => rw [dc,map_zero]
      | ha x y hx hy => rw [map_add,map_add,hx,hy,add_zero]
      | hj x v hx =>
        have h : ev (l v) = 0 := by
          have he (i : Fin n) : ev (X i) = 0 := MvPolynomial.eval_X _
          simp [lv,he]
        rw [dj,Algebra.smul_def,map_sub,map_mul,rb,map_mul,hx]
        simp [h]
    let ρ : Finset (Fin n) → R →ₐ[k] R := fun S : Finset (Fin n) => MvPolynomial.aeval (fun i => if i ∈ S then X i else (0 : R))
    have rx (S : Finset (Fin n)) (i : Fin n) : ρ S (X i) = if i ∈ S then X i else 0 :=
      MvPolynomial.aeval_X _ _
    let T := fun (S : Finset (Fin n)) (v : V) => (Sum.elim
      (fun i => (if i ∈ S then ρ S (t v i) else 0) - ∑ j, a j i * ρ S (v (.inr j)))
      (fun j => ρ S (v (.inr j))) : V)
    have lt (S : Finset (Fin n)) (v : V) : l (T S v) = ρ S (l v) := by
      rw [lv,lv,map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_mul,rx]
      have e : t (T S v) i = if i ∈ S then ρ S (t v i) else 0 := by
        simp only [t,T,Sum.elim_inl,Sum.elim_inr,sub_add_cancel]
      rw [e]
      split <;> simp
    have bp (S : Finset (Fin n)) : ∃ p : E →ₐ[k] E,
        (∀ b, p (algebraMap R E b) = algebraMap R E (ρ S b)) ∧ ∀ v, p (J v) = J (T S v) := by
      apply build E ((algebraMap R E).comp (ρ S).toRingHom)
        (fun b x => Algebra.commutes (ρ S b) x) _ (fun v => J (T S v))
      · intro v u
        rw [← map_add]
        congr 1
        funext i
        cases i with
        | inr j => simp [V,T]
        | inl i =>
          simp only [V,T,Sum.elim_inl,ta,map_add,Pi.add_apply,mul_add,Finset.sum_add_distrib]
          split <;> abel
      · intro b v
        change J _ = algebraMap R E (ρ S b) * J _
        rw [← Algebra.smul_def,← map_smul]
        congr 1
        funext i
        cases i with
        | inr j => simp [V,T]
        | inl i =>
          simp only [V,T,Sum.elim_inl,ts,map_mul,Pi.smul_apply,smul_eq_mul,
            mul_sub,Finset.mul_sum,mul_left_comm]
          split <;> simp
      · exact fun v => ExteriorAlgebra.ι_sq_zero _
      · intro b
        change algebraMap R E (ρ S (algebraMap k R b)) = _
        rw [(ρ S).commutes,IsScalarTower.algebraMap_apply k R E]
    choose p pc pj using bp
    have chain (S : Finset (Fin n)) (x : E) : d (p S x) = p S (d x) := by
      induction x using ind with
      | h₁ b => rw [pc,dc,dc,map_zero]
      | ha x y hx hy => simp only [map_add,hx,hy]
      | hj x v hx =>
        rw [map_mul,pj,dj,lt,hx,dj,map_sub,map_mul,pj,Algebra.smul_def,Algebra.smul_def,
          map_mul,pc]
    have top (x : E) : p Finset.univ x = x := by
      have h (b : R) : ρ Finset.univ b = b := by
        induction b using MvPolynomial.induction_on with
        | C b => exact (ρ Finset.univ).commutes b
        | add b c hb hc => rw [map_add,hb,hc]
        | mul_X b i hb => change ρ _ (b*X i) = _; rw [map_mul,rx,hb,if_pos (Finset.mem_univ i)]
      induction x using ind with
      | h₁ b => rw [pc,h]
      | ha x y hx hy => rw [map_add,hx,hy]
      | hj x v hx =>
        have e : T Finset.univ v = v := by
          funext i
          cases i <;> simp [T,t,h]
        rw [map_mul,pj,e,hx]
    have bot (x : E) : p ∅ x = s (r x) := by
      have h (b : R) : ρ ∅ b = C (ev b) := by
        induction b using MvPolynomial.induction_on with
        | C b => rw [show ev (MvPolynomial.C b) = b from MvPolynomial.eval_C b]; exact (ρ ∅).commutes b
        | add b c hb hc => rw [map_add,map_add,map_add,hb,hc]
        | mul_X b i hb =>
          change ρ ∅ (b*X i) = C (ev (b*X i))
          rw [map_mul,rx,map_mul,show ev (X i) = 0 from MvPolynomial.eval_X _]
          simp
      induction x using ind with
      | h₁ b =>
        rw [pc,h,rb]
        change _ = s (algebraMap k L (ev b))
        rw [s.commutes,IsScalarTower.algebraMap_apply k R E]; rfl
      | ha x y hx hy => rw [map_add,map_add,map_add,hx,hy]
      | hj x v hx =>
        have e : T ∅ v = liftGen (red v) := by
          funext i
          cases i <;> simp [T,liftGen,red,h,C]
        rw [map_mul,pj,e,hx,map_mul,rj,map_mul,sj]
    have step (S : Finset (Fin n)) (i : Fin n) (hi : i ∉ S) (x : E) (hx : d x = 0) :
        ∃ y, p (insert i S) x - p S x = d y := by
      let U := insert i S
      let e : V := Pi.single (Sum.inl i) 1
      have le : l e = X i := by
        simp [lv,t,e,Pi.single_apply]
      have div (b : R) : X i ∣ ρ U b - ρ S b := by
        induction b using MvPolynomial.induction_on with
        | C b =>
          change X i ∣ ρ U (algebraMap k R b) - ρ S (algebraMap k R b)
          rw [(ρ U).commutes,(ρ S).commutes,sub_self]; exact dvd_zero _
        | add b c hb hc =>
          rw [map_add,map_add,add_sub_add_comm]
          exact dvd_add hb hc
        | mul_X b j hb =>
          change X i ∣ ρ U (b*X j) - ρ S (b*X j)
          rw [map_mul,map_mul,rx,rx]
          by_cases h : j = i
          · subst j; simp [U,hi]
          have hh : j ∈ U ↔ j ∈ S := by simp [U,h]
          rw [if_congr hh rfl rfl,← sub_mul]
          exact dvd_mul_of_dvd_left hb _
      have vec (v : V) : ∃ u : V, ∃ b : R, T U v - T S v = X i • u + b • e := by
        let z := T U v - T S v
        let b := z (.inl i)
        have hv (j : Fin n ⊕ Fin m) : X i ∣ (z - b • e) j := by
          cases j with
          | inr j => simpa [V,z,e,T] using div (v (.inr j))
          | inl j =>
            by_cases h : j = i
            · subst j; simp [V,b,e]
            have hh : j ∈ U ↔ j ∈ S := by simp [U,h]
            have hd : X i ∣ (∑ r, a r j * ρ U (v (.inr r))) - ∑ r, a r j * ρ S (v (.inr r)) := by
              rw [← Finset.sum_sub_distrib]
              apply Finset.dvd_sum
              intro r _
              rw [← mul_sub]
              exact dvd_mul_of_dvd_right (div _) _
            simp only [V,z,T,Pi.sub_apply,Pi.smul_apply,e,Pi.single_apply,Sum.inl.injEq,h,
              if_false,smul_zero,sub_zero,Sum.elim_inl,hh]
            rw [sub_sub_sub_comm]
            apply dvd_sub _ hd
            split
            · exact div _
            · simp
        choose u hu using hv
        refine ⟨u,b,sub_eq_iff_eq_add.mp ?_⟩
        funext j
        exact hu j
      have dec (z : E) : ∃ y w : E, p U z - p S z = X i • y + J e * w := by
        induction z using ind with
        | h₁ b =>
          obtain ⟨q,hq⟩ := div b
          refine ⟨algebraMap R E q,0,?_⟩
          rw [pc,pc,← map_sub,hq,map_mul,Algebra.smul_def,mul_zero,add_zero]
        | ha z z' h h' =>
          obtain ⟨y,w,h⟩ := h
          obtain ⟨y',w',h'⟩ := h'
          exact ⟨y+y',w+w',by rw [map_add,map_add,add_sub_add_comm,h,h',smul_add,mul_add]; abel⟩
        | hj z v h =>
          obtain ⟨y,w,h⟩ := h
          obtain ⟨u,b,hb⟩ := vec v
          have he : J (T S v) * J e = -(J e * J (T S v)) :=
            eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _)
          refine ⟨J u * p U z + J (T S v) * y,b • p U z - J (T S v) * w,?_⟩
          rw [map_mul,map_mul,pj,pj,show J (T U v) * p U z - J (T S v) * p S z =
            (J (T U v) - J (T S v)) * p U z + J (T S v) * (p U z - p S z) by
              rw [sub_mul,mul_sub]; abel,← map_sub,hb,map_add,map_smul,map_smul,h,
              right_distrib,mul_add,← mul_assoc _ (J e),he,neg_mul,mul_assoc,smul_mul_assoc,
              smul_mul_assoc,mul_smul_comm,smul_add,mul_sub,mul_smul_comm]
          abel
      obtain ⟨y,w,h⟩ := dec x
      have h0 : d (p U x - p S x) = 0 := by rw [map_sub,chain,chain,hx,map_zero,map_zero,sub_self]
      rw [h,map_add,map_smul,dj,le] at h0
      have hw := congrArg (fun z => J e * z) h0
      change J e * (X i • d y + (X i • w - J e * d w)) = J e * 0 at hw
      have sq : J e * J e = 0 := ExteriorAlgebra.ι_sq_zero _
      rw [mul_add,mul_sub,← mul_assoc _ (J e),sq,zero_mul,sub_zero,mul_zero,
        mul_smul_comm,mul_smul_comm,← smul_add] at hw
      have hz := cancel i (show X i • (J e * d y + J e * w) = X i • (0 : E) by rw [hw,smul_zero])
      refine ⟨J e * y,?_⟩
      change p U x - p S x = _
      rw [h,dj,le,eq_neg_of_add_eq_zero_right hz,sub_eq_add_neg]
    have exactness (x : E) (hx : d x = 0) : ∃ y, x - s (r x) = d y := by
      have aux (S : Finset (Fin n)) : ∃ y, p S x - s (r x) = d y := by
        induction S using Finset.induction_on with
        | empty => exact ⟨0,by rw [bot,sub_self,map_zero]⟩
        | @insert i S hi ih =>
          obtain ⟨y,hy⟩ := ih
          obtain ⟨w,hw⟩ := step S i hi x hx
          exact ⟨w+y,by rw [map_add,← hw,← hy]; abel⟩
      simpa only [top] using aux Finset.univ
    refine ⟨d,r,s,d1,dd,dj,rb,rj,sj,rs,rd,exactness,?_⟩
    intro F hf hv
    let G := r.comp (F.comp s)
    let A : W →ₗ[k] W := ExteriorAlgebra.ιInv.comp (G.toLinearMap.comp H)
    have ag (w : W) : G (H w) = H (A w) := by
      obtain ⟨u,hu⟩ := hv (liftGen w)
      change F (J (liftGen w)) = J u at hu
      have e : G (H w) = H (red u) := by
        change r (F (s (H w))) = _
        rw [sj,hu,rj]
      change G (H w) = H (ExteriorAlgebra.ιInv (G (H w)))
      rw [e,show ExteriorAlgebra.ιInv (H (red u)) = red u from ExteriorAlgebra.ι_leftInverse _]
    have ge : G = ExteriorAlgebra.map A := by
      apply ExteriorAlgebra.hom_ext
      apply LinearMap.ext
      intro w
      exact (ag w).trans (ExteriorAlgebra.map_apply_ι A w).symm
    refine ⟨A,?_,?_⟩
    · intro x hx
      obtain ⟨y,hy⟩ := exactness x hx
      rw [← ge]
      change r (F x) = r (F (s (r x)))
      apply sub_eq_zero.mp
      rw [← map_sub,← map_sub,hy,← hf,rd]
    · intro B hB
      apply LinearMap.ext
      intro w
      apply (ExteriorAlgebra.ι_inj k _ _).mp
      have e := hB (s (H w)) (rs (H w)).1
      rw [(rs (H w)).2] at e
      exact (ExteriorAlgebra.map_apply_ι B w).symm.trans (e.symm.trans (ag w))
