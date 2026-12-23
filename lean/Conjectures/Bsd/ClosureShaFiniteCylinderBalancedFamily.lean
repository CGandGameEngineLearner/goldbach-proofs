import Mathlib
import Conjectures.Bsd.ClosureShaProbAndDisjoint

theorem Conjectures.Bsd.ClosureShaFiniteCylinderBalancedFamily : (∀ (ι : Type*) [Finite ι] (γ : ι → Type*)
  (r : ∀ i, OAI.NumberTheory.ShaFiniteness.TapeBits → γ i)
  (B : ι → Finset ℕ),
  (∀ i, DependsOn (r i) (B i : Set ℕ)) →
  (∀ i (p : γ i → Prop),
    OAI.NumberTheory.ShaFiniteness.prob (fun w => p (r i w)) =
      OAI.NumberTheory.ShaFiniteness.frac (fun x : (B i) → Bool =>
        p (r i (OAI.NumberTheory.ShaFiniteness.truncBits x)))) ∧
  (∀ i (p : γ i → Prop),
    OAI.NumberTheory.ShaFiniteness.prob (fun w => p (r i w)) * (2 : ℝ) ^ (B i).card =
      (Nat.card {x : (B i) → Bool //
        p (r i (OAI.NumberTheory.ShaFiniteness.truncBits x))} : ℝ)) ∧
  (∀ i (q : OAI.NumberTheory.ShaFiniteness.Reg (γ i)),
    (∀ w, r i w = q w) → OAI.NumberTheory.ShaFiniteness.Balanced (r i)) ∧
  (∀ i j, Disjoint (B i : Set ℕ) (B j : Set ℕ) →
    OAI.NumberTheory.ShaFiniteness.Balanced (r i) → OAI.NumberTheory.ShaFiniteness.Balanced (r j) →
      OAI.NumberTheory.ShaFiniteness.Balanced (fun w => (r i w, r j w))) ∧
  (∀ (p : ∀ i, γ i → Prop) (t : Finset ι),
    Pairwise (fun i j => Disjoint (B i : Set ℕ) (B j : Set ℕ)) →
    OAI.NumberTheory.ShaFiniteness.prob (fun w => ∀ i ∈ t, p i (r i w)) =
      Finset.prod t (fun i => OAI.NumberTheory.ShaFiniteness.prob (fun w => p i (r i w)))) ∧
  (Pairwise (fun i j => Disjoint (B i : Set ℕ) (B j : Set ℕ)) →
    (∀ i, OAI.NumberTheory.ShaFiniteness.Balanced (r i)) →
    OAI.NumberTheory.ShaFiniteness.Balanced (fun w i => r i w))) := by
  classical
  open OAI.NumberTheory.ShaFiniteness Filter in
    intro ι _ γ r B dep
    have cylinder (t : Finset ℕ) (p : TapeBits → Prop) (hp : DependsOn p (t : Set ℕ)) :
        prob p = frac (fun x : t → Bool => p (truncBits x)) := by
      apply Tendsto.limUnder_eq
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ultrafilter.of_le atTop (eventually_ge_atTop t)] with s hs
      let fst (x : s → Bool) (y : t → Bool) : s → Bool :=
        fun i => if hi : i.val ∈ t then y ⟨i.val, hi⟩ else x i
      let snd (x : s → Bool) : t → Bool := fun i => x ⟨i.val, hs i.prop⟩
      let flip : (s → Bool) × (t → Bool) → (s → Bool) × (t → Bool) :=
        fun z => (fst z.1 z.2, snd z.1)
      have inv : Function.Involutive flip := by
        rintro ⟨x,y⟩
        apply Prod.ext
        · funext i
          by_cases hi : i.val ∈ t <;> simp [flip, fst, snd, hi]
        · funext i
          simp [flip, fst, snd, i.prop]
      let P (x : s → Bool) := p (truncBits x)
      let Q (y : t → Bool) := p (truncBits y)
      have eq (x : s → Bool) : P x = Q (snd x) := by
        apply hp
        intro i hi
        change i ∈ t at hi
        simp [truncBits, snd, hi, hs hi]
      let e : {x // P x} × (t → Bool) ≃ {y // Q y} × (s → Bool) :=
        (Equiv.prodSubtypeFstEquivSubtypeProd (p := P)).symm.trans
          ((Equiv.subtypeEquiv ((inv.toPerm flip).trans (Equiv.prodComm _ _))
            (fun z => by exact (eq z.1).to_iff)).trans
            (Equiv.prodSubtypeFstEquivSubtypeProd (p := Q)))
      have count := Nat.card_congr e
      rw [Nat.card_prod, Nat.card_prod] at count
      have ns : (0 : ℝ) < Nat.card (s → Bool) := by exact_mod_cast Nat.card_pos
      have nt : (0 : ℝ) < Nat.card (t → Bool) := by exact_mod_cast Nat.card_pos
      unfold frac
      apply (div_eq_div_iff nt.ne' ns.ne').2
      exact_mod_cast count.symm
    have event (i : ι) (p : γ i → Prop) : DependsOn (fun w => p (r i w)) (B i : Set ℕ) :=
      fun _ _ h => congrArg p (dep i h)
    have first (i : ι) (p : γ i → Prop) := cylinder (B i) _ (event i p)
    have many (p : ∀ i, γ i → Prop) (t : Finset ι)
        (hd : Pairwise (fun i j => Disjoint (B i : Set ℕ) (B j : Set ℕ))) :
        prob (fun w => ∀ i ∈ t, p i (r i w)) =
        ∏ i ∈ t, prob (fun w => p i (r i w)) := by
      induction t using Finset.induction_on with
      | empty =>
        have h : DependsOn (fun _ : TapeBits => True) (↑(∅ : Finset ℕ) : Set ℕ) :=
          fun _ _ _ => rfl
        simp only [Finset.notMem_empty, IsEmpty.forall_iff, implies_true, Finset.prod_empty]
        rw [cylinder _ _ h]
        simp [frac, Nat.card_eq_fintype_card]
      | @insert i t ni ih =>
        rw [Finset.prod_insert ni, ← ih]
        simp only [Finset.forall_mem_insert]
        apply Conjectures.Bsd.ClosureShaProbAndDisjoint (I := B i) (J := ↑(t.biUnion B))
          ⟨B i, event i (p i)⟩ (event i (p i))
        · intro x y h
          apply propext
          exact forall_congr' fun j => forall_congr' fun hj => (congrArg (p j) (dep j
            (fun a ha => h a (Finset.mem_biUnion.mpr ⟨j,hj,ha⟩)))).to_iff
        · apply Set.disjoint_left.mpr
          intro x hx hy
          obtain ⟨j,hj,hxj⟩ := Finset.mem_biUnion.mp hy
          exact Set.disjoint_left.mp (hd (show i ≠ j from fun he => ni (he.symm ▸ hj))) hx hxj
    refine ⟨first, ?_, ?_, ?_, many, ?_⟩
    · intro i p
      rw [first, frac, Nat.card_fun]
      simp only [Nat.card_eq_fintype_card, Fintype.card_bool, Fintype.card_coe,
        Nat.cast_pow, Nat.cast_ofNat]
      exact div_mul_cancel₀ _ (by positivity)
    · intro i q hr
      have dq : DependsOn (r i) (q.bits : Set ℕ) := by
        intro x y hxy
        rw [hr,hr]
        exact congrArg q.code (funext fun k => hxy k.val k.prop)
      refine ⟨⟨q.bits,dq⟩,Finite.of_equiv _ q.code,?_⟩
      intro a
      rw [cylinder q.bits _ (fun _ _ h => congrArg (fun t => t = a) (dq h))]
      have read (x : q.bits → Bool) : r i (truncBits x) = q.code x := by
        rw [hr]
        apply congrArg q.code
        funext j
        simp [truncBits, j.prop]
      have one : Nat.card {x : q.bits → Bool // r i (truncBits x) = a} = 1 := by
        apply Nat.card_eq_one_iff_unique.mpr
        refine ⟨⟨fun x y => Subtype.ext (q.code.injective ?_)⟩,
          ⟨⟨q.code.symm a, by rw [read, q.code.apply_symm_apply]⟩⟩⟩
        exact ((read x.val).symm.trans x.property).trans ((read y.val).symm.trans y.property).symm
      rw [frac, one, Nat.card_congr q.code, Nat.cast_one, one_div]
    · intro i j hd bi bj
      let fi := bi.finite
      let fj := bj.finite
      refine ⟨⟨B i ∪ B j, ?_⟩, inferInstance, ?_⟩
      · intro x y hxy
        exact Prod.ext (dep i (fun a ha => hxy a (Finset.mem_union_left _ ha)))
          (dep j (fun a ha => hxy a (Finset.mem_union_right _ ha)))
      · rintro ⟨a,b⟩
        simp only [Prod.mk.injEq]
        rw [Conjectures.Bsd.ClosureShaProbAndDisjoint
          ⟨B i,event i (fun v => v = a)⟩ (event i (fun v => v = a)) (event j (fun v => v = b)) hd,
          bi.prob_eq, bj.prob_eq, Nat.card_prod, Nat.cast_mul, mul_inv]
    · intro hd hb
      let fi := Fintype.ofFinite ι
      let fg : ∀ i, Finite (γ i) := fun i => (hb i).finite
      refine ⟨⟨Finset.univ.biUnion B, ?_⟩, inferInstance, ?_⟩
      · intro x y hxy
        exact funext fun i => dep i (fun a ha => hxy a
          (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,ha⟩))
      · intro a
        have g := many (fun i v => v = a i) Finset.univ hd
        simp only [Finset.mem_univ, forall_const, ← funext_iff] at g
        rw [g, Nat.card_pi, Nat.cast_prod, ← Finset.prod_inv_distrib]
        exact Finset.prod_congr rfl fun i _ => (hb i).prob_eq _
