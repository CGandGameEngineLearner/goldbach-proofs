import Mathlib

namespace Orbit4

theorem blocks {G Γ : Type} [Group G] [Group Γ] (α : Γ →* MulAut G)
    (n m : ℕ) (hn : 0 < n) (hf : Finite ↥α.range) (hm : Nat.card ↥α.range * n ≤ m) :
    ∃ (σ : Γ →* Equiv.Perm (Fin m)) (b : Γ → Fin n → Fin m),
      (∀ g h i j, b g i = b h j ↔ α g = α h ∧ i = j) ∧
      (∀ g h i, σ g (b h i) = b (g*h) i) ∧
      (∀ i, (¬ ∃ g s t, i = b g s ∧ i = b g t) → ∀ g, σ g i = i) ∧
      ∀ g, σ g = 1 ↔ α g = 1 := by
  classical
  let _ : Fintype ↥α.range := Fintype.ofFinite _
  let R := Fin (m - Nat.card ↥α.range * n)
  let B := ↥α.range × Fin n
  have hcard : Fintype.card (B ⊕ R) = Fintype.card (Fin m) := by
    simp only [B, R, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
      ← Nat.card_eq_fintype_card (α := ↥α.range)]
    exact Nat.add_sub_of_le hm
  let e : (B ⊕ R) ≃ Fin m := Fintype.equivOfCardEq hcard
  let b := fun (g : Γ) (i : Fin n) => e (.inl (α.rangeRestrict g, i))
  let p : Γ → Equiv.Perm (Fin m) := fun g =>
    e.symm.trans ((Equiv.sumCongr
      (Equiv.prodCongr (Equiv.mulLeft (α.rangeRestrict g)) (Equiv.refl (Fin n)))
      (Equiv.refl R)).trans e)
  have hleft (g h : Γ) (i : Fin n) : p g (b h i) = b (g*h) i := by
    simp only [b, p, Equiv.trans_apply, Equiv.symm_apply_apply, map_mul]
    rfl
  have hright (g : Γ) (v : R) : p g (e (.inr v)) = e (.inr v) := by
    simp only [p, Equiv.trans_apply, Equiv.symm_apply_apply]
    rfl
  have casesB (i : Fin m) : (∃ h t, i = b h t) ∨ ∃ v, i = e (.inr v) := by
    obtain ⟨z, rfl⟩ := e.surjective i
    rcases z with ⟨a,t⟩ | v
    · obtain ⟨h, rfl⟩ := α.rangeRestrict_surjective a
      exact Or.inl ⟨h,t,rfl⟩
    · exact Or.inr ⟨v,rfl⟩
  have hbe (g h : Γ) (i j : Fin n) : b g i = b h j ↔ α g = α h ∧ i = j := by
    simp only [b, e.injective.eq_iff, Sum.inl.injEq]
    constructor
    · intro hpair
      have hα : α.rangeRestrict g = α.rangeRestrict h := congrArg Prod.fst hpair
      exact ⟨congrArg Subtype.val hα, congrArg Prod.snd hpair⟩
    · rintro ⟨hα,hij⟩
      exact Prod.ext (show α.rangeRestrict g = α.rangeRestrict h from Subtype.ext hα) hij
  let σ : Γ →* Equiv.Perm (Fin m) :=
    { toFun := p
      map_one' := by
        apply Equiv.ext
        intro i
        rcases casesB i with ⟨h,t,rfl⟩ | ⟨v,rfl⟩
        · rw [hleft, one_mul]
          rfl
        · exact hright 1 v
      map_mul' := by
        intro g h
        apply Equiv.ext
        intro i
        change p (g*h) i = p g (p h i)
        rcases casesB i with ⟨a,t,rfl⟩ | ⟨v,rfl⟩
        · rw [hleft, hleft, hleft, mul_assoc]
        · rw [hright, hright, hright] }
  refine ⟨σ, b, hbe, hleft, ?_, ?_⟩
  · intro i ho g
    rcases casesB i with ⟨h,t,he⟩ | ⟨v,rfl⟩
    · exact (ho ⟨h,t,t,he,he⟩).elim
    · exact hright g v
  · intro g
    constructor
    · intro he
      let t : Fin n := ⟨0, hn⟩
      have hx : b (g*1) t = b 1 t := (hleft g 1 t).symm.trans
        (congrArg (fun s : Equiv.Perm (Fin m) => s (b 1 t)) he)
      simpa only [mul_one, map_one] using ((hbe _ _ _ _).mp hx).1
    · intro he
      apply Equiv.ext
      intro i
      change p g i = i
      rcases casesB i with ⟨h,t,rfl⟩ | ⟨v,rfl⟩
      · rw [hleft, hbe, map_mul, he, one_mul]
        exact ⟨rfl,rfl⟩
      · exact hright g v

end Orbit4

namespace Orbit4

variable {k Γ : Type} [Field k] [Group Γ] {n m : ℕ}
    (G : Subgroup (Matrix (Fin n) (Fin n) k)ˣ) (α : Γ →* MulAut G)
    (b : Γ → Fin n → Fin m)
    (hb : ∀ g h i j, b g i = b h j ↔ α g = α h ∧ i = j)

include hb

theorem blockMul (M N : Matrix (Fin m) (Fin m) k)
    (hm : ∀ i j, (¬ ∃ g s t, i = b g s ∧ j = b g t) → i ≠ j → M i j = 0)
    (g : Γ) (i j : Fin n) :
    (M*N) (b g i) (b g j) =
      ((M.submatrix (b g) (b g)) * (N.submatrix (b g) (b g))) i j := by
  have hi : Function.Injective (b g) := fun s t h => ((hb g g s t).mp h).2
  rw [Matrix.mul_apply, Matrix.mul_apply]
  let F := fun q => M (b g i) q * N q (b g j)
  have hs : ∑ q ∈ Finset.univ.image (b g), F q = ∑ q, F q := by
    refine Finset.sum_subset (Finset.subset_univ _) ?_
    intro q _ hq
    have hn (t : Fin n) : q ≠ b g t := fun he =>
      hq (Finset.mem_image.mpr ⟨t, Finset.mem_univ _, he.symm⟩)
    have ho : ¬ ∃ h s t, b g i = b h s ∧ q = b h t := by
      rintro ⟨h,s,t,he,rfl⟩
      exact hn t ((hb h g t t).mpr ⟨((hb g h i s).mp he).1.symm,rfl⟩)
    exact mul_eq_zero_of_left (hm _ _ ho (hn i).symm) _
  rw [Finset.sum_image hi.injOn] at hs
  exact hs.symm

theorem blockOutside (M N : Matrix (Fin m) (Fin m) k)
    (hm : ∀ i j, (¬ ∃ g s t, i = b g s ∧ j = b g t) → i ≠ j → M i j = 0)
    (hn : ∀ i j, (¬ ∃ g s t, i = b g s ∧ j = b g t) → i ≠ j → N i j = 0)
    (i j : Fin m) (ho : ¬ ∃ g s t, i = b g s ∧ j = b g t) :
    (M*N) i j = M i j * N j j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single j]
  · intro q _ hq
    by_cases hqj : ∃ g s t, q = b g s ∧ j = b g t
    · obtain ⟨g,s,t,rfl,rfl⟩ := hqj
      have hi : i ≠ b g s := fun he => ho ⟨g,s,t,he,rfl⟩
      refine mul_eq_zero_of_left (hm _ _ ?_ hi) _
      rintro ⟨g',u,v,hu,hv⟩
      exact ho ⟨g,u,t,hu.trans ((hb g' g u u).mpr
        ⟨((hb g g' s v).mp hv).1.symm,rfl⟩),rfl⟩
    · exact mul_eq_zero_of_right _ (hn _ _ hqj hq)
  · exact fun hj => (hj (Finset.mem_univ _)).elim

theorem realize :
    ∃ (H : Subgroup (Matrix (Fin m) (Fin m) k)ˣ) (e : G ≃* H),
      (∀ x g i j, (e x).val.val (b g i) (b g j) = (α g⁻¹ x).val.val i j) ∧
      (∀ x i j, (¬ ∃ g s t, i = b g s ∧ j = b g t) →
        (e x).val.val i j = (1 : Matrix (Fin m) (Fin m) k) i j) := by
  classical
  let P := fun i j (u : Γ × Fin n × Fin n) => i = b u.1 u.2.1 ∧ j = b u.1 u.2.2
  let A : G → Matrix (Fin m) (Fin m) k := fun x => Matrix.of fun i j =>
    if h : ∃ u, P i j u then
      (α (Classical.choose h).1⁻¹ x).val.val (Classical.choose h).2.1 (Classical.choose h).2.2
    else (1 : Matrix (Fin m) (Fin m) k) i j
  have ha (x : G) (g : Γ) (i j : Fin n) :
      A x (b g i) (b g j) = (α g⁻¹ x).val.val i j := by
    have he : ∃ u, P (b g i) (b g j) u := ⟨(g,i,j),rfl,rfl⟩
    dsimp only [A, Matrix.of_apply]
    rw [dite_eq_left he]
    obtain ⟨hi,hj⟩ := Classical.choose_spec he
    obtain ⟨hag,hii⟩ := (hb _ _ _ _).mp hi
    have hjj := ((hb _ _ _ _).mp hj).2
    rw [map_inv, map_inv, ← hag, ← hii, ← hjj]
  have ho (x : G) (i j : Fin m) (h : ¬ ∃ g s t, i = b g s ∧ j = b g t) :
      A x i j = (1 : Matrix (Fin m) (Fin m) k) i j := by
    have he : ¬ ∃ u, P i j u := by
      rintro ⟨⟨g,s,t⟩,hi,hj⟩
      exact h ⟨g,s,t,hi,hj⟩
    exact dite_eq_right he
  have hz (x : G) (i j : Fin m) (h : ¬ ∃ g s t, i = b g s ∧ j = b g t) (hne : i ≠ j) :
      A x i j = 0 := (ho x i j h).trans (Matrix.one_apply_ne hne)
  have h1 : A 1 = 1 := by
    apply Matrix.ext
    intro i j
    by_cases h : ∃ g s t, i = b g s ∧ j = b g t
    · obtain ⟨g,s,t,rfl,rfl⟩ := h
      rw [ha, map_one]
      change (1 : Matrix (Fin n) (Fin n) k) s t = (1 : Matrix (Fin m) (Fin m) k) _ _
      simp only [Matrix.one_apply, hb, eq_self, true_and]
    · exact ho _ _ _ h
  have hmul (x y : G) : A (x*y) = A x * A y := by
    apply Matrix.ext
    intro i j
    by_cases h : ∃ g s t, i = b g s ∧ j = b g t
    · obtain ⟨g,s,t,rfl,rfl⟩ := h
      rw [ha, map_mul, blockMul G α b hb _ _ (hz x) g s t]
      change ((α g⁻¹ x).val.val * (α g⁻¹ y).val.val) s t = _
      rw [Matrix.mul_apply, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun u _ => by simp only [Matrix.submatrix_apply, ha]
    · rw [blockOutside G α b hb _ _ (hz x) (hz y) i j h, ho _ i j h, ho _ i j h]
      by_cases hij : i = j
      · subst j
        rw [ho _ i i h, Matrix.one_apply_eq, one_mul]
      · rw [Matrix.one_apply_ne hij, zero_mul]
  let ρ : G →* (Matrix (Fin m) (Fin m) k)ˣ :=
    { toFun := fun x => ⟨A x, A x⁻¹, by rw [← hmul, mul_inv_cancel, h1],
        by rw [← hmul, inv_mul_cancel, h1]⟩
      map_one' := Units.ext h1
      map_mul' := fun x y => Units.ext (hmul x y) }
  have hi : Function.Injective ρ := by
    intro x y he
    apply Subtype.ext
    apply Units.ext
    apply Matrix.ext
    intro i j
    have h : A x (b 1 i) (b 1 j) = A y (b 1 i) (b 1 j) :=
      congrArg (fun u : (Matrix (Fin m) (Fin m) k)ˣ => u.val (b 1 i) (b 1 j)) he
    simpa only [ha, inv_one, map_one, MulAut.one_apply] using h
  exact ⟨ρ.range, MonoidHom.ofInjective hi, ha, ho⟩

end Orbit4

namespace Orbit4
open MvPolynomial
open scoped Classical

abbrev Sq (k : Type) (n : ℕ) := Matrix (Fin n) (Fin n) k
abbrev Idx (n : ℕ) := Bool × Fin n × Fin n

variable {k Γ R : Type} [Field k] [Group Γ] [CommRing R] {n m : ℕ}

def point (x : (Sq k n)ˣ) (i : Idx n) : k :=
  if i.1 then x.val i.2.1 i.2.2 else x.inv i.2.1 i.2.2

def cut (c : Fin n → Fin m) (i : Idx n) : Idx m :=
  (i.1,c i.2.1,c i.2.2)

def vset (G : Subgroup (Sq k n)ˣ) (ι : R →+* k) (f : MvPolynomial (Idx n) R) : Prop :=
  ∀ g ∈ G, eval₂Hom ι (point g) f = 0

def closedG (G : Subgroup (Sq k n)ˣ) (ι : R →+* k) : Prop :=
  ∀ g : (Sq k n)ˣ, (∀ f, vset G ι f → eval₂Hom ι (point g) f = 0) → g ∈ G

section
variable (G : Subgroup (Sq k n)ˣ) (α : Γ →* MulAut G)
  (b : Γ → Fin n → Fin m) (H : Subgroup (Sq k m)ˣ) (e : G ≃* H)
  (he : ∀ x g i j, (e x).val.val (b g i) (b g j) = (α g⁻¹ x).val.val i j)
  (hout : ∀ x i j, (¬ ∃ g s t, i = b g s ∧ j = b g t) → (e x).val.val i j = (1 : Sq k m) i j)

include he in
theorem point_in (x : G) (g : Γ) (i : Idx n) :
    point (e x).val (cut (b g) i) = point (α g⁻¹ x).val i := by
  rcases i with ⟨c,i,j⟩
  cases c
  · have h := he x⁻¹ g i j
    rw [map_inv,map_inv] at h
    exact h
  · exact he x g i j

include hout in
theorem point_off (x : G) (i : Idx m) (ho : ¬ ∃ g s t, i.2.1 = b g s ∧ i.2.2 = b g t) :
    point (e x).val i = (1 : Sq k m) i.2.1 i.2.2 := by
  rcases i with ⟨c,i,j⟩
  cases c
  · have h := hout x⁻¹ i j ho
    rw [map_inv] at h
    exact h
  · exact hout x i j ho

include he in
theorem point_proj (x : G) :
    point (e x).val ∘ cut (b 1) = point x.val := by
  ext i
  have h := point_in G α b H e he x 1 i
  rw [inv_one,map_one] at h
  exact h

include he hout in
theorem poly_map (ι : R →+* k)
    (hf : ∀ g i, ∃ f : MvPolynomial (Idx n) R, ∀ x : G,
      point (α g x).val i = eval₂Hom ι (point x.val) f) :
    ∀ i : Idx m, ∃ f : MvPolynomial (Idx n) R,
      ∀ x : G, point (e x).val i = eval₂Hom ι (point x.val) f := by
  rintro ⟨c,i,j⟩
  by_cases h : ∃ g s t, i = b g s ∧ j = b g t
  · obtain ⟨g,s,t,rfl,rfl⟩ := h
    obtain ⟨f,hf⟩ := hf g⁻¹ (c,s,t)
    exact ⟨f,fun x => (point_in G α b H e he x g (c,s,t)).trans (hf x)⟩
  · refine ⟨if i = j then 1 else 0, fun x => ?_⟩
    rw [point_off G b H e hout x (c,i,j) h]
    simp [Matrix.one_apply, apply_ite (eval₂Hom ι (point x.val))]

end

noncomputable def mat (y : Idx n → k) (c : Bool) : Sq k n :=
  Matrix.of fun i j => y (c,i,j)

theorem read_units (G : Subgroup (Sq k n)ˣ) (ι : R →+* k) (hG : closedG G ι)
    (y : Idx n → k) (hy : ∀ f, vset G ι f → eval₂Hom ι y f = 0) :
    ∃ x : G, point x.val = y := by
  have eq (c : Bool) (i j : Fin n) :
      (mat y c * mat y (!c)) i j = (1 : Sq k n) i j := by
    let p : MvPolynomial (Idx n) R :=
      (∑ t : Fin n, X (c,i,t) * X (!c,t,j)) - if i = j then 1 else 0
    have ev (z : Idx n → k) : eval₂Hom ι z p =
        (mat z c * mat z (!c)) i j - (1 : Sq k n) i j := by
      simp only [p,map_sub,map_sum,map_mul,eval₂Hom_X',Matrix.mul_apply,mat,
        Matrix.of_apply,Matrix.one_apply,apply_ite (eval₂Hom ι z),map_one,map_zero]
    apply sub_eq_zero.mp
    rw [← ev]
    apply hy
    intro x _
    rw [ev]
    apply sub_eq_zero.mpr
    cases c
    · exact congrArg (fun B : Sq k n => B i j) x.inv_val
    · exact congrArg (fun B : Sq k n => B i j) x.val_inv
  let u : (Sq k n)ˣ := ⟨mat y true,mat y false,Matrix.ext (eq true),Matrix.ext (eq false)⟩
  have hu : point u = y := by
    funext a
    rcases a with ⟨c,i,j⟩
    cases c <;> rfl
  exact ⟨⟨u,hG u (by rw [hu]; exact hy)⟩,hu⟩

theorem closed_transfer (G : Subgroup (Sq k n)ˣ) (H : Subgroup (Sq k m)ˣ)
    (e : G ≃* H) (c : Fin n → Fin m) (proj : ∀ x, point (e x).val ∘ cut c = point x.val)
    (ι : R →+* k) (hG : closedG G ι)
    (hp : ∀ i : Idx m, ∃ f : MvPolynomial (Idx n) R,
      ∀ x : G, point (e x).val i = eval₂Hom ι (point x.val) f) : closedG H ι := by
  intro z hz
  obtain ⟨x,hx⟩ := read_units G ι hG (point z ∘ cut c) (by
    intro f hf
    change eval₂ ι _ _ = _
    rw [← eval₂_rename]
    apply hz
    intro a ha
    obtain ⟨u,hu⟩ := e.surjective ⟨a,ha⟩
    change eval₂ ι (point (⟨a,ha⟩ : H).val) _ = _
    rw [← hu,eval₂_rename,proj]
    exact hf _ u.property)
  suffices h : z = (e x).val by rw [h]; exact (e x).property
  apply Units.ext
  ext i j
  obtain ⟨p,hp⟩ := hp (true,i,j)
  let f : MvPolynomial (Idx m) R := X (true,i,j) - rename (cut c) p
  have ev (a : (Sq k m)ˣ) : eval₂Hom ι (point a) f =
      point a (true,i,j) - eval₂Hom ι (point a ∘ cut c) p := by
    unfold f
    rw [map_sub,eval₂Hom_X']
    exact congrArg (fun r => point a (true,i,j) - r) (eval₂_rename ι (cut c) (point a) p)
  have hv : vset H ι f := by
    intro a ha
    obtain ⟨u,hu⟩ := e.surjective ⟨a,ha⟩
    rw [ev]
    have heq := congrArg Subtype.val hu
    change (e u).val = a at heq
    rw [← heq,proj,hp u,sub_self]
  have h := hz f hv
  rw [ev,← hx,← hp x] at h
  exact sub_eq_zero.mp h

end Orbit4

namespace Orbit4

open MvPolynomial
variable {I J k B : Type} [Field k]

noncomputable def jet (x h : I → k) (f : MvPolynomial I k) : k :=
  (MvPolynomial.eval₂ (Polynomial.C : k →+* Polynomial k)
    (fun i => Polynomial.C (x i) + Polynomial.X * Polynomial.C (h i)) f).coeff 1

private theorem jet_const (x h : I → k) (f : MvPolynomial I k) :
    (MvPolynomial.eval₂ (Polynomial.C : k →+* Polynomial k)
      (fun i => Polynomial.C (x i) + Polynomial.X * Polynomial.C (h i)) f).coeff 0 =
      MvPolynomial.eval x f := by
  induction f using MvPolynomial.induction_on with
  | C => simp
  | add p q hp hq => simp only [eval₂_add, Polynomial.coeff_add, map_add, hp, hq]
  | mul_X p i hp =>
    rw [eval₂_mul, Polynomial.mul_coeff_zero, hp, eval₂_X, map_mul, eval_X]
    simp

theorem jet_C (x h : I → k) (a : k) : jet x h (C a) = 0 := by
  simp [jet]

theorem jet_X (x h : I → k) (i : I) : jet x h (X i) = h i := by
  simp [jet, Polynomial.mul_coeff_one]

theorem jet_add (x h : I → k) (p q : MvPolynomial I k) :
    jet x h (p + q) = jet x h p + jet x h q := by
  simp only [jet, eval₂_add, Polynomial.coeff_add]

theorem jet_sub (x h : I → k) (p q : MvPolynomial I k) :
    jet x h (p - q) = jet x h p - jet x h q := by
  simp only [jet, eval₂_sub, Polynomial.coeff_sub]

theorem jet_mul (x h : I → k) (p q : MvPolynomial I k) :
    jet x h (p * q) = eval x p * jet x h q + jet x h p * eval x q := by
  unfold jet
  rw [eval₂_mul, Polynomial.mul_coeff_one, jet_const, jet_const]

theorem jet_sum (x h : I → k) (s : Finset B) (f : B → MvPolynomial I k) :
    jet x h (∑ i ∈ s, f i) = ∑ i ∈ s, jet x h (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [jet]
  | @insert i s hi ih => rw [Finset.sum_insert hi, jet_add, ih, Finset.sum_insert hi]

theorem jet_linear (x : I → k) (f : MvPolynomial I k) (a : k) (h u : I → k) :
    jet x (a • h + u) f = a * jet x h f + jet x u f := by
  induction f using MvPolynomial.induction_on with
  | C => simp [jet_C]
  | add p q hp hq =>
    rw [jet_add, hp, hq, jet_add, jet_add]
    ring
  | mul_X p i hp =>
    simp only [jet_mul, hp, jet_X, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring

theorem jet_zero_dir (x : I → k) (f : MvPolynomial I k) : jet x 0 f = 0 := by
  induction f using MvPolynomial.induction_on with
  | C => exact jet_C _ _ _
  | add p q hp hq => simp [jet_add, hp, hq]
  | mul_X p i hp => simp [jet_mul, jet_X, hp]

noncomputable def jetL (x : I → k) (f : MvPolynomial I k) : (I → k) →ₗ[k] k where
  toFun h := jet x h f
  map_add' h u := by simpa using jet_linear x f 1 h u
  map_smul' a h := by simpa [jet_zero_dir] using jet_linear x f a h 0

theorem eval_bind (x : I → k) (P : J → MvPolynomial I k) (f : MvPolynomial J k) :
    eval x (bind₁ P f) = eval (fun j => eval x (P j)) f :=
  eval₂Hom_bind₁ (RingHom.id k) x P f

theorem jet_bind (x h : I → k) (P : J → MvPolynomial I k) (f : MvPolynomial J k) :
    jet x h (bind₁ P f) = jet (fun j => eval x (P j)) (fun j => jet x h (P j)) f := by
  induction f using MvPolynomial.induction_on with
  | C => rw [bind₁_C_right, jet_C, jet_C]
  | add p q hp hq => rw [map_add, jet_add, hp, hq, jet_add]
  | mul_X p i hp => rw [map_mul, jet_mul, hp, eval_bind, bind₁_X_right, jet_mul, jet_X, eval_X]

theorem transport (x h : I → k) (P : J → MvPolynomial I k) (p : B → I → k)
    (ht : ∀ f, (∀ b, eval (p b) f = 0) → jet x h f = 0) (f : MvPolynomial J k)
    (hf : ∀ b, eval (fun j => eval (p b) (P j)) f = 0) :
    jet (fun j => eval x (P j)) (fun j => jet x h (P j)) f = 0 := by
  rw [← jet_bind]
  exact ht _ fun b => (eval_bind (p b) P f).trans (hf b)

end Orbit4

namespace Orbit4

open MvPolynomial

theorem jet_inverse {k : Type} [Field k] {n : ℕ} (h : Bool × Fin n × Fin n → k) :
    let M := Matrix (Fin n) (Fin n) k
    let pt := fun (x : Mˣ) (i : Bool × Fin n × Fin n) =>
      if i.1 then x.val i.2.1 i.2.2 else x.inv i.2.1 i.2.2
    (∀ f, (∀ x : Mˣ, eval (pt x) f = 0) → jet (pt 1) h f = 0) →
      ∀ i j, h (false,i,j) = -h (true,i,j) := by
  classical
  intro M pt ht i j
  let f : MvPolynomial (Bool × Fin n × Fin n) k :=
    (∑ l : Fin n, X (true,i,l) * X (false,l,j)) - C ((1 : M) i j)
  have hv (x : Mˣ) : eval (pt x) f = 0 := by
    unfold f
    rw [map_sub, map_sum, eval_C, sub_eq_zero]
    simp only [map_mul, eval_X, pt, Bool.false_eq_true, ↓reduceIte]
    exact congrArg (fun a : M => a i j) x.val_inv
  have he := ht f hv
  unfold f at he
  rw [jet_sub, jet_C, sub_zero, jet_sum] at he
  have hp (b : Bool) (u v : Fin n) :
      pt 1 (b,u,v) = if u = v then 1 else 0 := by
    cases b <;> exact Matrix.one_apply (α := k) (i := u) (j := v)
  apply eq_neg_of_add_eq_zero_left
  simpa [jet_mul, jet_X, hp, ite_mul, mul_ite, Finset.sum_add_distrib] using he

end Orbit4

namespace Orbit4

open MvPolynomial

variable {k : Type} [Field k] {n m : ℕ}

def tangent (G : Subgroup (Sq k n)ˣ) (h : Idx n → k) : Prop :=
  ∀ f, (∀ x : G, eval (point x.val) f = 0) → jet (point (1 : (Sq k n)ˣ)) h f = 0

theorem tangent_congr {G : Subgroup (Sq k n)ˣ} {h : Idx n → k} (ht : tangent G h)
    (f g : MvPolynomial (Idx n) k) (hfg : ∀ x : G, eval (point x.val) f = eval (point x.val) g) :
    jet (point (1 : (Sq k n)ˣ)) h f = jet (point (1 : (Sq k n)ˣ)) h g := by
  rw [← sub_eq_zero, ← jet_sub]
  apply ht
  intro x
  rw [map_sub, hfg x, sub_self]

theorem tangent_map {G : Subgroup (Sq k n)ˣ} {H : Subgroup (Sq k m)ˣ}
    (e : G ≃* H) (P : Idx m → MvPolynomial (Idx n) k)
    (he : ∀ j (x : G), eval (point x.val) (P j) = point (e x).val j)
    {h : Idx n → k} (ht : tangent G h) :
    tangent H (jet (point (1 : (Sq k n)ˣ)) h ∘ P) := by
  have heval (x : G) : (fun j => eval (point x.val) (P j)) = point (e x).val :=
    funext fun j => he j x
  have he1 := heval 1
  rw [map_one] at he1
  intro f hf
  have hv (x : G) : eval (fun j => eval (point x.val) (P j)) f = 0 := by
    rw [heval]
    exact hf _
  have hjet := transport (point (1 : G).val) h P (fun x : G => point x.val) ht f hv
  rw [he1] at hjet
  exact hjet

theorem tangent_iff (G : Subgroup (Sq k n)ˣ) (H : Subgroup (Sq k m)ˣ)
    (e : G ≃* H) (c : Fin n → Fin m) (P : Idx m → MvPolynomial (Idx n) k)
    (he : ∀ j (x : G), eval (point x.val) (P j) = point (e x).val j)
    (hp : ∀ x : G, point (e x).val ∘ cut c = point x.val) :
    (∀ h, tangent G h → tangent H (jet (point (1 : (Sq k n)ˣ)) h ∘ P) ∧
      (jet (point (1 : (Sq k n)ˣ)) h ∘ P) ∘ cut c = h) ∧
    ∀ h', tangent H h' → tangent G (h' ∘ cut c) ∧
      jet (point (1 : (Sq k n)ˣ)) (h' ∘ cut c) ∘ P = h' := by
  let Q : Idx n → MvPolynomial (Idx m) k := fun i => X (cut c i)
  have hQ (i : Idx n) (y : H) : eval (point y.val) (Q i) = point (e.symm y).val i := by
    obtain ⟨x, rfl⟩ := e.surjective y
    rw [e.symm_apply_apply]
    unfold Q; rw [eval_X]; exact congrFun (hp x) i
  have hQeval (y : H) : (fun i => eval (point y.val) (Q i)) = point (e.symm y).val :=
    funext fun i => hQ i y
  have hQ1 := hQeval 1
  rw [map_one] at hQ1
  constructor
  · intro h ht
    refine ⟨tangent_map e P he ht, ?_⟩
    funext i
    have hv (x : G) : eval (point x.val) (P (cut c i)) = eval (point x.val) (X i) := by
      rw [eval_X, he]
      exact congrFun (hp x) i
    exact (tangent_congr ht _ _ hv).trans (jet_X _ _ _)
  · intro h' ht
    have hQd : (fun i => jet (point (1 : H).val) h' (Q i)) = h' ∘ cut c :=
      funext fun i => jet_X _ _ (cut c i)
    have hback := tangent_map e.symm Q hQ ht
    change tangent G (fun i => jet (point (1 : H).val) h' (Q i)) at hback
    rw [hQd] at hback
    refine ⟨hback, ?_⟩
    funext j
    have hv (y : H) : eval (point y.val) (bind₁ Q (P j)) = eval (point y.val) (X j) := by
      rw [eval_bind, hQeval, he, e.apply_symm_apply, eval_X]
    have hg := tangent_congr ht _ _ hv
    change jet (point (1 : H).val) h' (bind₁ Q (P j)) = jet (point (1 : H).val) h' (X j) at hg
    rw [jet_bind, hQ1, hQd, jet_X] at hg
    exact hg

end Orbit4

namespace Orbit4

variable {k Γ : Type} [Field k] [IsAlgClosed k] [Group Γ] {r n m : ℕ}

theorem character_ext (a b : Fin r → ℤ)
    (h : ∀ t : Fin r → kˣ, (∏ i, t i ^ a i) = ∏ i, t i ^ b i) : a = b := by
  funext j
  have he (u : kˣ) : u ^ a j = u ^ b j := by
    let t : Fin r → kˣ := fun i => if i = j then u else 1
    have hp (c : Fin r → ℤ) : (∏ i, t i ^ c i) = u ^ c j := by
      rw [Finset.prod_eq_single j]
      · simp [t]
      · intro i _ hi
        simp [t, hi]
      · simp
    exact (hp a).symm.trans ((h t).trans (hp b))
  let A := (a j - b j).toNat
  let B := (b j - a j).toNat
  have hab : (A : ℤ) - B = a j - b j := by unfold A B; omega
  have hu (u : kˣ) : u ^ A = u ^ B := by
    apply div_eq_one.mp
    rw [← zpow_natCast, ← zpow_natCast u B, div_eq_mul_inv, ← zpow_sub, hab, zpow_sub, he, mul_inv_cancel]
  have hp : (Polynomial.X : Polynomial k) ^ (A+1) = Polynomial.X ^ (B+1) := by
    apply Polynomial.funext
    intro z
    rw [Polynomial.eval_pow, Polynomial.eval_pow, Polynomial.eval_X, pow_succ, pow_succ]
    by_cases hz : z = 0
    · simp [hz]
    · have hh : z ^ A = z ^ B := by
        simpa using congrArg Units.val (hu (Units.mk0 z hz))
      rw [hh]
  have hn := congrArg Polynomial.natDegree hp
  rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_X_pow] at hn
  omega

private theorem agreeSpan (w : Fin n → Fin r → ℤ)
    (hspan : ∀ a : Fin r → ℤ, ∃ e : Fin n → ℤ, ∀ j, a j = ∑ i, e i * w i j)
    (D D' : (Fin r → ℤ) ≃ₗ[ℤ] (Fin r → ℤ)) (he : ∀ i, D (w i) = D' (w i)) :
    D = D' := by
  apply LinearEquiv.ext
  intro a
  obtain ⟨e, h⟩ := hspan a
  have ha : a = ∑ i, e i • w i := by
    funext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, h j]
  rw [ha, map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, map_smul, he]

theorem d_eq (G : Subgroup (Matrix (Fin n) (Fin n) k)ˣ) (w : Fin n → Fin r → ℤ)
    (α : Γ →* MulAut G) (d : Γ →* ((Fin r → ℤ) ≃ₗ[ℤ] (Fin r → ℤ)))
    (hspan : ∀ a : Fin r → ℤ, ∃ e : Fin n → ℤ, ∀ j, a j = ∑ i, e i * w i j)
    (htor : ∀ t : Fin r → kˣ, ∃ x ∈ G, x.val =
      Matrix.diagonal (fun i => (∏ j, t j ^ w i j).val))
    (hd : ∀ g (x : G) (t : Fin r → kˣ), x.val.val =
      Matrix.diagonal (fun i => (∏ j, t j ^ w i j).val) →
      (α g x).val.val = Matrix.diagonal (fun i => (∏ j, t j ^ (d g⁻¹ (w i)) j).val)) :
    ∀ g h, α g = α h → d g = d h := by
  intro g h he
  apply agreeSpan w hspan
  intro i
  apply character_ext (k := k)
  intro t
  obtain ⟨x, hx, ht⟩ := htor t
  have ha : α g⁻¹ = α h⁻¹ := by rw [map_inv, map_inv, he]
  have a := hd g⁻¹ ⟨x, hx⟩ t ht
  have b := hd h⁻¹ ⟨x, hx⟩ t ht
  rw [ha, inv_inv] at a
  rw [inv_inv] at b
  have e := congrArg (fun M : Matrix (Fin n) (Fin n) k => M i i) (a.symm.trans b)
  apply Units.ext
  simpa only [Matrix.diagonal_apply_eq] using e

omit [IsAlgClosed k] in
theorem makeWeights (G : Subgroup (Matrix (Fin n) (Fin n) k)ˣ)
    (w : Fin n → Fin r → ℤ) (α : Γ →* MulAut G)
    (d : Γ →* ((Fin r → ℤ) ≃ₗ[ℤ] (Fin r → ℤ)))
    (hspan : ∀ a : Fin r → ℤ, ∃ e : Fin n → ℤ, ∀ j, a j = ∑ i, e i * w i j)
    (heq : ∀ g h, α g = α h → d g = d h)
    (b : Γ → Fin n → Fin m) (σ : Γ →* Equiv.Perm (Fin m))
    (hb : ∀ g h i j, b g i = b h j ↔ α g = α h ∧ i = j)
    (hs : ∀ g h i, σ g (b h i) = b (g*h) i)
    (ho : ∀ i, (¬ ∃ g s t, i = b g s ∧ i = b g t) → ∀ g, σ g i = i) :
    ∃ W : Fin m → Fin r → ℤ, (∀ g i, W (b g i) = d g (w i)) ∧
      (∀ i, (¬ ∃ g s t, i = b g s ∧ i = b g t) → W i = 0 ∧ ∀ g, σ g i = i) ∧
      ∀ g, (∀ i, W (σ g i) = W i) ↔ d g = 1 := by
  classical
  have ex (i : Fin m) : ∃ v : Fin r → ℤ,
      (∀ g j, i = b g j → v = d g (w j)) ∧ ((¬ ∃ g s t, i = b g s ∧ i = b g t) → v = 0) := by
    by_cases h : ∃ g j, i = b g j
    · obtain ⟨a, u, rfl⟩ := h
      refine ⟨d a (w u), ?_, fun hn => (hn ⟨a, u, u, rfl, rfl⟩).elim⟩
      intro g j hg
      obtain ⟨h₁, h₂⟩ := (hb a g u j).mp hg
      rw [heq a g h₁, h₂]
    · exact ⟨0, fun g j e => (h ⟨g, j, e⟩).elim, fun _ => rfl⟩
  choose W hW hoW using ex
  have hw (g : Γ) (i : Fin n) : W (b g i) = d g (w i) := hW _ g i rfl
  refine ⟨W, hw, fun i h => ⟨hoW i h, ho i h⟩, ?_⟩
  intro g
  constructor
  · intro hg
    apply agreeSpan w hspan
    intro i
    have he := hg (b 1 i)
    rw [hs, mul_one, hw, hw, map_one] at he
    exact he
  · intro hg i
    by_cases hi : ∃ h j, i = b h j
    · obtain ⟨h, j, rfl⟩ := hi
      rw [hs, hw, hw, map_mul, hg, one_mul]
    · exact congrArg W (ho i (fun ⟨h,j,_,e,_⟩ => hi ⟨h,j,e⟩) g)

end Orbit4

namespace Orbit4

open MvPolynomial

variable {I J B k : Type} [Field k] {r : ℕ}

noncomputable def charVal (t : Fin r → kˣ) (a : Fin r → ℤ) : k :=
  (∏ i, t i ^ a i).val

theorem jetWeight [IsAlgClosed k]
    (u : I → Fin r → ℤ) (v : J → Fin r → ℤ) (a : Fin r → ℤ)
    (x h : I → k) (p : B → I → k) (P : J → MvPolynomial I k)
    (ht : ∀ f, (∀ b, eval (p b) f = 0) → jet x h f = 0)
    (hx : ∀ i, x i ≠ 0 → u i = 0) (hh : ∀ i, h i ≠ 0 → u i = a)
    (he : ∀ (t : Fin r → kˣ) b j, eval (fun i => charVal t (u i) * p b i) (P j) =
      charVal t (v j) * eval (p b) (P j)) :
    ∀ j, jet x h (P j) ≠ 0 → v j = a := by
  intro j hj
  apply character_ext (k := k)
  intro t
  let R : I → MvPolynomial I k := fun i => C (charVal t (u i)) * X i
  have hR (y : I → k) : (fun i => eval y (R i)) = (fun i => charVal t (u i) * y i) := by
    funext i
    rw [show R i = C (charVal t (u i)) * X i by rfl, map_mul, eval_C, eval_X]
  have hX : (fun i => eval x (R i)) = x := by
    rw [hR]
    funext i
    by_cases hi : x i = 0
    · simp [hi]
    · simp [hx i hi, charVal]
  have hH : (fun i => jet x h (R i)) = charVal t a • h := by
    funext i
    simp only [R, jet_mul, eval_C, jet_C, zero_mul, add_zero, jet_X, Pi.smul_apply, smul_eq_mul]
    by_cases hi : h i = 0
    · rw [hi, mul_zero, mul_zero]
    · rw [hh i hi]
  have hvan (b : B) :
      eval (p b) (bind₁ R (P j) - C (charVal t (v j)) * P j) = 0 := by
    rw [map_sub, map_mul, eval_C, eval_bind, hR, he, sub_self]
  have hdiff := ht _ hvan
  rw [jet_sub, jet_bind, hX, hH, jet_mul, eval_C, jet_C, zero_mul, add_zero] at hdiff
  have hscale : jet x (charVal t a • h) (P j) = charVal t a * jet x h (P j) := by
    simpa only [add_zero, jet_zero_dir] using jet_linear x (P j) (charVal t a) h 0
  rw [hscale] at hdiff
  apply Units.ext
  exact mul_right_cancel₀ hj (sub_eq_zero.mp hdiff).symm

end Orbit4

namespace Orbit4

open MvPolynomial

variable {k : Type} [Field k] {n m r : ℕ}

private theorem charShift (t : Fin r → kˣ) (a b : Fin r → ℤ) :
    charVal t (a - b) * charVal t b = charVal t a := by
  unfold charVal
  rw [← Units.val_mul, ← Finset.prod_mul_distrib]
  apply congrArg Units.val
  apply Finset.prod_congr rfl
  intro i _
  rw [← zpow_add, Pi.sub_apply, sub_add_cancel]

theorem torusCoord (w : Fin n → Fin r → ℤ) (t : Fin r → kˣ)
    (y : (Sq k n)ˣ) (hy : y.val = Matrix.diagonal fun i => charVal t (w i))
    (x : (Sq k n)ˣ) (j : Idx n) :
    point (y * x * y⁻¹) j = charVal t (w j.2.1 - w j.2.2) * point x j := by
  have aux (u : (Sq k n)ˣ) (i l : Fin n) :
      (y * u * y⁻¹).val i l = charVal t (w i - w l) * u.val i l := by
    have hh : (y * u * y⁻¹).val * y.val = y.val * u.val := by
      change (y * u * y⁻¹ * y).val = (y * u).val
      rw [mul_assoc, inv_mul_cancel, mul_one]
    have hij := congrArg (fun M : Sq k n => M i l) hh
    change ((y * u * y⁻¹).val * y.val) i l = (y.val * u.val) i l at hij
    have hn : charVal t (w l) ≠ 0 := Units.ne_zero _
    apply mul_right_cancel₀ hn
    have hz : (y * u * y⁻¹).val i l * charVal t (w l) = charVal t (w i) * u.val i l := by
      simpa only [hy, Matrix.mul_diagonal, Matrix.diagonal_mul] using hij
    rw [hz, mul_right_comm (charVal t (w i - w l)), charShift]
  obtain ⟨c,i,l⟩ := j
  cases c
  · change ((y * x * y⁻¹)⁻¹).val i l = charVal t (w i - w l) * (x⁻¹).val i l
    rw [mul_inv_rev, inv_inv, mul_inv_rev, ← mul_assoc]
    exact aux x⁻¹ i l
  · exact aux x i l

theorem pinWeight [IsAlgClosed k] (G : Subgroup (Sq k n)ˣ) (H : Subgroup (Sq k m)ˣ)
    (w : Fin n → Fin r → ℤ) (W : Fin m → Fin r → ℤ) (e : G ≃* H)
    (P : Idx m → MvPolynomial (Idx n) k)
    (htor : ∀ t : Fin r → kˣ, ∃ g ∈ G, g.val = Matrix.diagonal fun i => charVal t (w i))
    (hit : ∀ (x : G) (t : Fin r → kˣ),
      (e x).val.val = Matrix.diagonal (fun i => charVal t (W i)) ↔
        x.val.val = Matrix.diagonal (fun i => charVal t (w i)))
    (heval : ∀ i (x : G), point (e x).val i = eval (point x.val) (P i))
    (a : Fin r → ℤ) (t : Sq k n) (ht : ∀ i j, t i j ≠ 0 → w i - w j = a)
    (htangent : ∀ f : MvPolynomial (Idx n) k, (∀ x ∈ G, eval (point x) f = 0) →
      jet (point (1 : (Sq k n)ˣ))
        (fun z : Idx n => if z.1 then t z.2.1 z.2.2 else (-t) z.2.1 z.2.2) f = 0) :
    ∀ i j, jet (point (1 : (Sq k n)ˣ))
      (fun z : Idx n => if z.1 then t z.2.1 z.2.2 else (-t) z.2.1 z.2.2)
      (P (true,i,j)) ≠ 0 → W i - W j = a := by
  let u (i : Idx n) := w i.2.1 - w i.2.2
  let v (i : Idx m) := W i.2.1 - W i.2.2
  let h (z : Idx n) := if z.1 then t z.2.1 z.2.2 else (-t) z.2.1 z.2.2
  let p (x : G) := point x.val
  have hx : ∀ z : Idx n, point (1 : (Sq k n)ˣ) z ≠ 0 → u z = 0 := by
    rintro ⟨c,i,j⟩ hz
    by_cases hij : i = j
    · exact sub_eq_zero.mpr (congrArg w hij)
    · exfalso
      apply hz
      cases c <;> exact Matrix.one_apply_ne hij
  have hh : ∀ z : Idx n, h z ≠ 0 → u z = a := by
    rintro ⟨c,i,j⟩ hz
    apply ht i j
    intro htij
    apply hz
    cases c <;> simp [h, htij]
  have hjet (f : MvPolynomial (Idx n) k) (hf : ∀ y : G, eval (p y) f = 0) :
      jet (point (1 : (Sq k n)ˣ)) h f = 0 :=
    htangent f (fun y hy => hf ⟨y, hy⟩)
  have he (s : Fin r → kˣ) (y : G) (j : Idx m) :
      eval (fun i => charVal s (u i) * p y i) (P j) =
        charVal s (v j) * eval (p y) (P j) := by
    obtain ⟨x, hxg, hxs⟩ := htor s
    let z : G := ⟨x,hxg⟩
    have hz : z.val.val = Matrix.diagonal fun i => charVal s (w i) := hxs
    have hp : (fun i => charVal s (u i) * p y i) = point (z * y * z⁻¹).val := by
      funext i
      exact (torusCoord w s z.val hz y.val i).symm
    rw [hp, ← heval]
    change point (e (z * y * z⁻¹)).val j = charVal s (v j) * eval (point y.val) (P j)
    rw [← heval, map_mul, map_mul, map_inv]
    exact torusCoord W s (e z).val ((hit z s).mpr hz) (e y).val j
  intro i j
  exact jetWeight u v a _ h p P hjet hx hh he (true,i,j)

end Orbit4

namespace Orbit4
open MvPolynomial
open scoped Classical
variable {k Γ : Type} [Field k] [Group Γ] {n m : ℕ}

def dir (t : Sq k n) (i : Idx n) : k :=
  if i.1 then t i.2.1 i.2.2 else (-t) i.2.1 i.2.2

def base (k : Type) [Field k] (n : ℕ) := point (1 : (Sq k n)ˣ)

noncomputable def dirL (k : Type) [Field k] (n : ℕ) : Sq k n →ₗ[k] (Idx n → k) where
  toFun t := dir t
  map_add' t u := by
    funext i
    rcases i with ⟨c,i,j⟩
    cases c <;> simp [dir, add_comm]
  map_smul' a t := by
    funext i
    rcases i with ⟨c,i,j⟩
    cases c <;> simp [dir]

noncomputable def deriv (P : Idx m → MvPolynomial (Idx n) k) : Sq k n →ₗ[k] Sq k m where
  toFun t := Matrix.of fun i j => jet (base k n) (dir t) (P (true,i,j))
  map_add' t u := by
    ext i j
    exact map_add ((jetL (base k n) (P (true,i,j))).comp (dirL k n)) t u
  map_smul' a t := by
    ext i j
    exact map_smul ((jetL (base k n) (P (true,i,j))).comp (dirL k n)) a t

theorem specialPoly (G : Subgroup (Sq k n)ˣ) (α : Γ →* MulAut G)
    (b : Γ → Fin n → Fin m) (hb : ∀ g h i j, b g i = b h j ↔ α g = α h ∧ i = j)
    (H : Subgroup (Sq k m)ˣ) (e : G ≃* H)
    (he : ∀ x g i j, (e x).val.val (b g i) (b g j) = (α g⁻¹ x).val.val i j)
    (hout : ∀ x i j, (¬ ∃ g s t, i = b g s ∧ j = b g t) → (e x).val.val i j = (1 : Sq k m) i j)
    (hp : ∀ i : Idx m, ∃ f : MvPolynomial (Idx n) k,
      ∀ x : G, point (e x).val i = eval (point x.val) f) :
    ∃ P : Idx m → MvPolynomial (Idx n) k, (∀ i x, point (e x).val i = eval (point x.val) (P i)) ∧
      (∀ t i j, deriv P t (b 1 i) (b 1 j) = t i j) ∧
      (∀ t i j, (¬ ∃ g s u, i = b g s ∧ j = b g u) → deriv P t i j = 0) := by
  have hi : Function.Injective (cut (b 1)) := by
    have hj : Function.Injective (b 1) := fun i j h => ((hb 1 1 i j).mp h).2
    rintro ⟨a,i,j⟩ ⟨a',i',j'⟩ h
    simp only [cut,Prod.mk.injEq] at h
    exact Prod.ext h.1 (Prod.ext (hj h.2.1) (hj h.2.2))
  have ex (i : Idx m) : ∃ f : MvPolynomial (Idx n) k,
      (∀ x : G, point (e x).val i = eval (point x.val) f) ∧
      (∀ j, i = cut (b 1) j → f = X j) ∧
      ((¬ ∃ g s t, i.2.1 = b g s ∧ i.2.2 = b g t) → ∀ h, jet (base k n) h f = 0) := by
    by_cases hz : ∃ j, i = cut (b 1) j
    · obtain ⟨j,rfl⟩ := hz
      refine ⟨X j,?_,fun u hu => congrArg X (hi hu),?_⟩
      · intro x
        rw [eval_X]
        exact congrFun (point_proj G α b H e he x) j
      · intro h
        exact (h ⟨1,j.2.1,j.2.2,rfl,rfl⟩).elim
    by_cases ho : ∃ g s t, i.2.1 = b g s ∧ i.2.2 = b g t
    · obtain ⟨f,hf⟩ := hp i
      exact ⟨f,hf,fun j h => (hz ⟨j,h⟩).elim,fun h => (h ho).elim⟩
    · refine ⟨C ((1 : Sq k m) i.2.1 i.2.2),?_,fun j h => (hz ⟨j,h⟩).elim,
        fun _ h => jet_C _ _ _⟩
      intro x
      rw [eval_C,point_off G b H e hout x i ho]
  choose P hP h1 h0 using ex
  refine ⟨P,hP,?_,?_⟩
  · intro t i j
    change jet (base k n) (dir t) (P (cut (b 1) (true,i,j))) = _
    rw [h1 _ _ rfl,jet_X]
    rfl
  · intro t i j ho
    exact h0 (true,i,j) ho (dir t)

theorem prime_transfer (G : Subgroup (Sq k n)ˣ) (H : Subgroup (Sq k m)ˣ)
    (e : G ≃* H) (P : Idx m → MvPolynomial (Idx n) k)
    (he : ∀ i x, point (e x).val i = eval (point x.val) (P i))
    (hp : ∀ f g, vset G (RingHom.id k) (f*g) → vset G (RingHom.id k) f ∨ vset G (RingHom.id k) g) :
    ∀ f g, vset H (RingHom.id k) (f*g) → vset H (RingHom.id k) f ∨ vset H (RingHom.id k) g := by
  have eq (f : MvPolynomial (Idx m) k) (x : G) :
      eval (point x.val) (bind₁ P f) = eval (point (e x).val) f := by
    rw [eval_bind,show (fun i => eval (point x.val) (P i)) = point (e x).val from
      funext fun i => (he i x).symm]
  have hviff (f : MvPolynomial (Idx m) k) :
      vset G (RingHom.id k) (bind₁ P f) ↔ vset H (RingHom.id k) f := by
    constructor
    · intro h a ha
      obtain ⟨x,hx⟩ := e.surjective ⟨a,ha⟩
      change eval (point (⟨a,ha⟩ : H).val) f = 0
      rw [← hx,← eq]
      exact h _ x.property
    · intro h a ha
      change eval (point (⟨a,ha⟩ : G).val) (bind₁ P f) = 0
      rw [eq]
      exact h _ (e ⟨a,ha⟩).property
  intro f g h
  rw [← hviff] at h
  rw [map_mul] at h
  exact (hp _ _ h).imp (hviff f).mp (hviff g).mp

end Orbit4

namespace Orbit4
open MvPolynomial
variable {k : Type} [Field k] {n m r : ℕ}

def pinning (G : Subgroup (Sq k n)ˣ) (w : Fin n → Fin r → ℤ)
    (a : Fin r → ℤ) (t : Sq k n) : Prop :=
  t ≠ 0 ∧ (∀ i j, t i j ≠ 0 → w i - w j = a) ∧
    ∀ f, (∀ x ∈ G, eval (point x) f = 0) → jet (base k n) (dir t) f = 0

theorem ptan {G : Subgroup (Sq k n)ˣ} {w : Fin n → Fin r → ℤ}
    {a : Fin r → ℤ} {t : Sq k n} (h : pinning G w a t) : tangent G (dir t) :=
  fun f hf => h.2.2 f (fun x hx => hf ⟨x,hx⟩)

theorem vector_dir {G : Subgroup (Sq k n)ˣ} {v : Idx n → k} (ht : tangent G v) :
    v = dir (mat v true) := by
  have h := jet_inverse v (fun f hf => ht f (fun x => hf x.val))
  funext j
  rcases j with ⟨c,i,j⟩
  cases c
  · exact h i j
  · rfl

theorem pins [IsAlgClosed k] (G : Subgroup (Sq k n)ˣ) (H : Subgroup (Sq k m)ˣ)
    (w : Fin n → Fin r → ℤ) (W : Fin m → Fin r → ℤ) (e : G ≃* H)
    (P : Idx m → MvPolynomial (Idx n) k) (c : Fin n → Fin m)
    (hw : ∀ i, W (c i) = w i)
    (htor : ∀ t : Fin r → kˣ, ∃ g ∈ G, g.val = Matrix.diagonal fun i => charVal t (w i))
    (hit : ∀ (x : G) (t : Fin r → kˣ),
      (e x).val.val = Matrix.diagonal (fun i => charVal t (W i)) ↔
        x.val.val = Matrix.diagonal (fun i => charVal t (w i)))
    (heval : ∀ i (x : G), point (e x).val i = eval (point x.val) (P i))
    (hp : ∀ x : G, point (e x).val ∘ cut c = point x.val)
    (hi : ∀ t i j, deriv P t (c i) (c j) = t i j) :
    ∀ a y, pinning H W a y ↔ ∃ t, pinning G w a t ∧ y = deriv P t := by
  obtain ⟨pos,neg⟩ := tangent_iff G H e c P (fun i x => (heval i x).symm) hp
  intro a y
  constructor
  · intro h
    let t : Sq k n := y.submatrix c c
    have eq : dir y ∘ cut c = dir t := by
      funext i
      rcases i with ⟨s,i,j⟩
      cases s <;> rfl
    obtain ⟨ht,hy⟩ := neg (dir y) (ptan h)
    rw [eq] at ht hy
    have hei : y = deriv P t := by
      ext i j
      exact (congrFun hy (true,i,j)).symm
    refine ⟨t,⟨?_,?_,fun f hf => ht f fun x => hf x.val x.property⟩,hei⟩
    · intro he
      rw [he,map_zero] at hei
      exact h.1 hei
    · intro i j hij
      rw [← hw i,← hw j]
      exact h.2.1 _ _ hij
  · rintro ⟨t,ht,rfl⟩
    refine ⟨?_,pinWeight G H w W e P htor hit heval a t ht.2.1 ht.2.2,?_⟩
    · intro hz
      apply ht.1
      ext i j
      rw [← hi t i j,hz]
      rfl
    · have hh := (pos _ (ptan ht)).1
      have hdir : jet (base k n) (dir t) ∘ P = dir (deriv P t) := vector_dir hh
      intro f hf
      rw [← hdir]
      exact hh f (fun x => hf _ x.property)

end Orbit4

namespace Orbit4

open MvPolynomial
variable {k Γ : Type} [Field k] [Group Γ] {n m : ℕ}

theorem tangent_dir {G : Subgroup (Sq k n)ˣ} {h : Idx n → k} (ht : tangent G h) :
    dir (mat h true) = h := by
  have hi := jet_inverse h (fun f hf => ht f (fun x => hf x.val))
  funext i
  rcases i with ⟨c,i,j⟩
  cases c
  · exact (hi i j).symm
  · rfl

theorem jet_last (G : Subgroup (Sq k n)ˣ) (α : Γ →* MulAut G)
    (b : Γ → Fin n → Fin m) (H : Subgroup (Sq k m)ˣ) (e : G ≃* H)
    (P : Idx m → MvPolynomial (Idx n) k) (F : Γ → Idx n → MvPolynomial (Idx n) k)
    (σ : Γ →* Equiv.Perm (Fin m))
    (he : ∀ x g i j, (e x).val.val (b g i) (b g j) = (α g⁻¹ x).val.val i j)
    (heval : ∀ i x, point (e x).val i = eval (point x.val) (P i))
    (hF : ∀ g (x : G) j, eval (point x.val) (F g j) = point (α g x).val j)
    (heq : ∀ g x i j, (e (α g x)).val.val (σ g i) (σ g j) = (e x).val.val i j)
    (t : Sq k n) (ht : tangent G (dir t)) (g : Γ) :
    (∀ i j, deriv P t (b g i) (b g j) = jet (base k n) (dir t) (F g⁻¹ (true,i,j))) ∧
    ∀ i j, deriv P (Matrix.of fun p q => jet (base k n) (dir t) (F g (true,p,q)))
      (σ g i) (σ g j) = deriv P t i j := by
  constructor
  · intro i j
    change jet (point (1 : (Sq k n)ˣ)) (dir t) (P (true,b g i,b g j)) =
      jet (point (1 : (Sq k n)ˣ)) (dir t) (F g⁻¹ (true,i,j))
    apply tangent_congr ht
    intro x
    rw [← heval, hF]
    exact he x g i j
  · have hmap (j : Idx n) (x : G) :
        eval (point x.val) (F g j) = point (α g x).val j := hF g x j
    have heF (x : G) : (fun j => eval (point x.val) (F g j)) = point (α g x).val :=
      funext fun j => hmap j x
    have he1 : (fun j => eval (base k n) (F g j)) = base k n := by
      have h := heF 1
      rw [map_one] at h
      exact h
    let d := jet (base k n) (dir t) ∘ F g
    have hd : tangent G d := tangent_map (α g) (F g) hmap ht
    intro i j
    have hv (x : G) :
        eval (point x.val) (bind₁ (F g) (P (true,σ g i,σ g j))) =
          eval (point x.val) (P (true,i,j)) := by
      rw [eval_bind, heF, ← heval, ← heval]
      exact heq g x i j
    have hj : jet (base k n) (dir t) (bind₁ (F g) (P (true,σ g i,σ g j))) =
        jet (base k n) (dir t) (P (true,i,j)) := tangent_congr ht _ _ hv
    rw [jet_bind, he1] at hj
    change jet (base k n) (dir (mat d true)) (P (true,σ g i,σ g j)) =
      jet (base k n) (dir t) (P (true,i,j))
    rw [tangent_dir hd]
    exact hj

end Orbit4

namespace Orbit4

variable {k Γ : Type} [Field k] [Group Γ] {n m r : ℕ}

abbrev torEv (t : Fin r → kˣ) (x : Fin r → ℤ) := ∏ i, t i ^ x i

abbrev torDiag (w : Fin n → Fin r → ℤ) (t : Fin r → kˣ) :=
  Matrix.diagonal fun i => (torEv t (w i)).val

section

variable (G : Subgroup (Matrix (Fin n) (Fin n) k)ˣ) (α : Γ →* MulAut G)
    (b : Γ → Fin n → Fin m)
    (hb : ∀ g h i j, b g i = b h j ↔ α g = α h ∧ i = j)
    (H : Subgroup (Matrix (Fin m) (Fin m) k)ˣ) (e : G ≃* H)
    (he : ∀ x g i j, (e x).val.val (b g i) (b g j) = (α g⁻¹ x).val.val i j)
    (heo : ∀ x i j, (¬ ∃ g s t, i = b g s ∧ j = b g t) →
        (e x).val.val i j = (1 : Matrix (Fin m) (Fin m) k) i j)
include hb he heo

theorem equivariant (σ : Γ →* Equiv.Perm (Fin m))
    (hσ : ∀ g h i, σ g (b h i) = b (g*h) i) :
    ∀ g x i j, (e (α g x)).val.val (σ g i) (σ g j) = (e x).val.val i j := by
  intro g x i j
  by_cases h : ∃ a s t, i = b a s ∧ j = b a t
  · obtain ⟨a,s,t,rfl,rfl⟩ := h
    have eq : α (g*a)⁻¹ (α g x) = α a⁻¹ x := by
      change (α (g*a)⁻¹ * α g) x = _
      rw [← map_mul, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
    rw [hσ, hσ, he, he, eq]
  · have hh : ¬ ∃ a s t, σ g i = b a s ∧ σ g j = b a t := by
      rintro ⟨a,s,t,hi,hj⟩
      apply h
      refine ⟨g⁻¹*a,s,t,(σ g).injective ?_,(σ g).injective ?_⟩
      · rw [hi, hσ, mul_inv_cancel_left]
      · rw [hj, hσ, mul_inv_cancel_left]
    rw [heo _ _ _ hh, heo _ _ _ h]
    simp only [Matrix.one_apply, (σ g).injective.eq_iff]

theorem torus (w : Fin n → Fin r → ℤ) (W : Fin m → Fin r → ℤ)
    (d : Γ →* ((Fin r → ℤ) ≃ₗ[ℤ] (Fin r → ℤ)))
    (hw : ∀ g i, W (b g i) = d g (w i))
    (hw0 : ∀ i, (¬ ∃ g s t, i = b g s ∧ i = b g t) → W i = 0)
    (ht : ∀ g (x : G) t, x.val.val = torDiag w t →
      (α g x).val.val = torDiag (fun i => d g⁻¹ (w i)) t) :
    ∀ (x : G) (t : Fin r → kˣ), (e x).val.val = torDiag W t ↔ x.val.val = torDiag w t := by
  intro x t
  have hdiag (g : Γ) (i j : Fin n) :
      torDiag W t (b g i) (b g j) = torDiag (fun p => d g (w p)) t i j := by
    simp only [torDiag, Matrix.diagonal_apply, hb, eq_self, true_and, hw]
  constructor
  · intro h
    apply Matrix.ext
    intro i j
    have hx : (e x).val.val (b 1 i) (b 1 j) = torDiag W t (b 1 i) (b 1 j) :=
      congrArg (fun M : Matrix (Fin m) (Fin m) k => M (b 1 i) (b 1 j)) h
    rw [he, inv_one, map_one, MulAut.one_apply, hdiag, map_one] at hx
    exact hx
  · intro h
    apply Matrix.ext
    intro i j
    by_cases hij : ∃ g s t, i = b g s ∧ j = b g t
    · obtain ⟨g,s,t',rfl,rfl⟩ := hij
      rw [he, ht g⁻¹ x t h, inv_inv, hdiag]
    · rw [heo _ _ _ hij]
      by_cases heq : i = j
      · subst j
        rw [Matrix.one_apply_eq, torDiag, Matrix.diagonal_apply_eq, hw0 _ hij]
        simp [torEv]
      · rw [Matrix.one_apply_ne heq, torDiag, Matrix.diagonal_apply_ne _ heq]

end

theorem model_torus
    (G : Subgroup (Matrix (Fin n) (Fin n) k)ˣ)
    (H : Subgroup (Matrix (Fin m) (Fin m) k)ˣ) (e : G ≃* H)
    (w : Fin n → Fin r → ℤ) (W : Fin m → Fin r → ℤ)
    (D : Finset ((Fin r → ℤ) × (Fin r → ℤ)))
    (old new : (Fin r → ℤ) → Prop) (b0 : Fin n → Fin m) (hi : Function.Injective b0)
    (h0 : ∀ i, W (b0 i) = w i)
    (ht : ∀ (x : G) (t : Fin r → kˣ), (e x).val.val = torDiag W t ↔ x.val.val = torDiag w t)
    (hs : ∀ a : Fin r → ℤ, ∃ v : Fin n → ℤ, ∀ j, a j = ∑ i, v i * w i j)
    (hex : ∀ t : Fin r → kˣ, ∃ g ∈ G, g.val = torDiag w t)
    (hcen : ∀ g ∈ G, (∀ t, Commute g.val (torDiag w t)) → ∃ t, g.val = torDiag w t)
    (hr : ∀ a b : Fin r → ℤ, (a,b) ∈ D ↔ old a ∧ (∑ i, a i * b i) = 2 ∧
      ∃ g ∈ G, ∀ t, g.val * torDiag w t * g.inv =
        torDiag w (fun i => t i / torEv t a ^ b i))
    (hroot : ∀ a, old a ↔ new a) :
    (∀ a : Fin r → ℤ, ∃ v : Fin m → ℤ, ∀ j, a j = ∑ i, v i * W i j) ∧
    (∀ t : Fin r → kˣ, ∃ g ∈ H, g.val = torDiag W t) ∧
    (∀ g ∈ H, (∀ t, Commute g.val (torDiag W t)) → ∃ t, g.val = torDiag W t) ∧
    (∀ a b : Fin r → ℤ, (a,b) ∈ D ↔ new a ∧ (∑ i, a i * b i) = 2 ∧
      ∃ g ∈ H, ∀ t, g.val * torDiag W t * g.inv =
        torDiag W (fun i => t i / torEv t a ^ b i)) := by
  have conjT (x : G) (s t : Fin r → kˣ) :
      (e x).val.val * torDiag W s * (e x).val.inv = torDiag W t ↔
        x.val.val * torDiag w s * x.val.inv = torDiag w t := by
    obtain ⟨y,hy,hys⟩ := hex s
    let z : G := ⟨y,hy⟩
    have hz : z.val.val = torDiag w s := hys
    have h := ht (x*z*x⁻¹) t
    rw [map_mul, map_mul, map_inv] at h
    rw [← (ht z s).mpr hz, ← hz]
    exact h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a
    obtain ⟨v,hv⟩ := hs a
    let V := Function.extend b0 v (fun _ => (0 : ℤ))
    refine ⟨V, fun j => ?_⟩
    have hs' : ∑ i ∈ Finset.univ.image b0, V i * W i j = ∑ i, V i * W i j := by
      refine Finset.sum_subset (Finset.subset_univ _) ?_
      intro i _ he
      have hn : ¬ ∃ t, b0 t = i := by simpa only [Finset.mem_image, Finset.mem_univ,
        true_and] using he
      simp only [V, Function.extend_apply' v (fun _ => (0 : ℤ)) i hn, zero_mul]
    rw [hv j, ← hs', Finset.sum_image hi.injOn]
    simp only [V, hi.extend_apply, h0]
  · intro t
    obtain ⟨g,hg,h⟩ := hex t
    exact ⟨(e ⟨g,hg⟩).val, (e ⟨g,hg⟩).property, (ht ⟨g,hg⟩ t).mpr h⟩
  · intro g hg h
    obtain ⟨x,hx⟩ := e.surjective ⟨g,hg⟩
    have hx' : (e x).val = g := congrArg Subtype.val hx
    have hcomm (t : Fin r → kˣ) : Commute x.val.val (torDiag w t) := by
      have h1 := (h t).eq
      rw [← hx'] at h1
      have hc : (e x).val.val * torDiag W t * (e x).val.inv = torDiag W t := by
        rw [h1, mul_assoc, Units.val_inv, mul_one]
      have h2 := (conjT x t t).mp hc
      have h3 := congrArg (fun M => M * x.val.val) h2
      change x.val.val * torDiag w t = torDiag w t * x.val.val
      simpa only [mul_assoc, Units.inv_val, mul_one] using h3
    obtain ⟨t,ht'⟩ := hcen x.val x.property hcomm
    exact ⟨t, by rw [← hx']; exact (ht x t).mpr ht'⟩
  · intro a b
    rw [hr, hroot]
    apply and_congr_right
    intro _
    apply and_congr_right
    intro _
    constructor
    · rintro ⟨g,hg,h⟩
      let x : G := ⟨g,hg⟩
      exact ⟨(e x).val, (e x).property, fun t => (conjT x t _).mpr (h t)⟩
    · rintro ⟨g,hg,h⟩
      obtain ⟨x,hx⟩ := e.surjective ⟨g,hg⟩
      have hx' : (e x).val = g := congrArg Subtype.val hx
      refine ⟨x.val, x.property, fun t => (conjT x t _).mp ?_⟩
      rw [hx']
      exact h t

end Orbit4

namespace Orbit4

private theorem power_nil {k : Type} [Field k] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) k) (h : IsNilpotent A) : A ^ n = 0 := by
  have hc := sub_eq_zero.mp (Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent h).eq_zero
  have he := Matrix.aeval_self_charpoly A
  rwa [hc, map_pow, Polynomial.aeval_X, Fintype.card_fin] at he

theorem radical {k Γ : Type} [Field k] [Group Γ] {n m : ℕ}
    (G : Subgroup (Matrix (Fin n) (Fin n) k)ˣ)
    (α : Γ →* MulAut G) (b : Γ → Fin n → Fin m)
    (hb : ∀ g h i j, b g i = b h j ↔ α g = α h ∧ i = j)
    (H : Subgroup (Matrix (Fin m) (Fin m) k)ˣ) (e : G ≃* H)
    (he : ∀ x g i j, (e x).val.val (b g i) (b g j) = (α g⁻¹ x).val.val i j)
    (hout : ∀ x i j, (¬ ∃ g s t, i = b g s ∧ j = b g t) →
      (e x).val.val i j = (1 : Matrix (Fin m) (Fin m) k) i j)
    (hr : ∀ N : Subgroup G, N.Normal → (∀ g ∈ N, (g.val.val-1)^n = 0) → N = ⊥) :
    ∀ N : Subgroup H, N.Normal → (∀ g ∈ N, (g.val.val-1)^m = 0) → N = ⊥ := by
  intro N hn hu
  have hi : Function.Injective (b 1) := fun _ _ h => ((hb 1 1 _ _).mp h).2
  have hk : N.comap e.toMonoidHom = ⊥ := by
    apply hr _ (hn.comap e.toMonoidHom)
    intro x hx
    let M := (e x).val.val - 1
    let A := x.val.val - 1
    have hm (i j) (h : ¬ ∃ g s t, i = b g s ∧ j = b g t) (_ : i ≠ j) :
        M i j = 0 := by
      rw [show M i j = (e x).val.val i j - (1 : Matrix (Fin m) (Fin m) k) i j from rfl,
        hout x i j h, sub_self]
    have ha : M.submatrix (b 1) (b 1) = A := by
      ext i j
      have h1 := congrArg (fun C : Matrix (Fin n) (Fin n) k => C i j)
        (Matrix.submatrix_one (α := k) (b 1) hi)
      change (e x).val.val (b 1 i) (b 1 j) - (1 : Matrix (Fin m) (Fin m) k) (b 1 i) (b 1 j) =
        x.val.val i j - (1 : Matrix (Fin n) (Fin n) k) i j
      rw [he, inv_one, map_one]
      exact congrArg (fun u : k => x.val.val i j - u) h1
    have hp (l : ℕ) : (M ^ l).submatrix (b 1) (b 1) = A ^ l := by
      induction l with
      | zero =>
        rw [pow_zero, pow_zero]
        exact Matrix.submatrix_one (b 1) hi
      | succ l ih =>
        rw [pow_succ' M, pow_succ' A]
        ext i j
        rw [Matrix.submatrix_apply, blockMul G α b hb M (M ^ l) hm 1 i j, ha, ih]
    have hz : M ^ m = 0 := hu (e x) hx
    apply power_nil A
    refine ⟨m, ?_⟩
    rw [← hp, hz]
    rfl
  apply bot_unique
  intro y hy
  obtain ⟨x, rfl⟩ := e.surjective y
  have hx : x ∈ N.comap e.toMonoidHom := hy
  rw [hk, Subgroup.mem_bot] at hx
  rw [Subgroup.mem_bot, hx, map_one]

end Orbit4

open Orbit4

set_option maxHeartbeats 4000000 in
theorem Conjectures.LanglandsBridges.V4EquivariantClosedOrbitRealization : (by
  classical
  exact
    ∀ (k Γ : Type) [Field k] [IsAlgClosed k] [Group Γ] (r n : ℕ),
    let J := Fin r
    let X := J → ℤ
    let M := fun m : ℕ => Matrix (Fin m) (Fin m) k
    let Z := fun m : ℕ => Bool × Fin m × Fin m
    let pair := fun a b : X => ∑ i, a i * b i
    let ev := fun (t : J → kˣ) (x : X) => ∏ i, t i ^ x i
    let T := fun {m : ℕ} (w : Fin m → X) (t : J → kˣ) =>
      Matrix.diagonal fun i => (ev t (w i)).val
    let coord := fun {m : ℕ} (a b : M m) (i : Z m) =>
      if i.1 then a i.2.1 i.2.2 else b i.2.1 i.2.2
    let pt := fun {m : ℕ} (x : (M m)ˣ) => coord x.val x.inv
    let diff := fun {m : ℕ} (f : MvPolynomial (Z m) k) (t : M m) =>
      (MvPolynomial.eval₂ (Polynomial.C : k →+* Polynomial k)
        (fun i => Polynomial.C (coord (1 : M m) 1 i) +
          (Polynomial.X : Polynomial k) * Polynomial.C (coord t (-t) i)) f).coeff 1
    let pin := fun {m : ℕ} (H : Subgroup (M m)ˣ) (w : Fin m → X) a (t : M m) =>
      t ≠ 0 ∧ (∀ i j, t i j ≠ 0 → w i - w j = a) ∧
      ∀ f, (∀ x ∈ H, MvPolynomial.eval (pt x) f = 0) → diff f t = 0
    let integral := fun {m : ℕ} (H : Subgroup (M m)ˣ) =>
      ∃ S : Set (MvPolynomial (Z m) ℤ), ∀ x : (M m)ˣ, (x ∈ H ↔
        ∀ f ∈ S, MvPolynomial.eval₂ (Int.castRingHom k) (pt x) f = 0)
    let model := fun {m : ℕ} (G : Subgroup (M m)ˣ) (w : Fin m → X) (D : Finset (X × X)) =>
      let van := fun f : MvPolynomial (Z m) k => ∀ g ∈ G, MvPolynomial.eval (pt g) f = 0
      let root := fun a : X => a ≠ 0 ∧ ∃ A, pin G w a A
      (∀ f h, van (f*h) → van f ∨ van h) ∧
      (∀ g : (M m)ˣ, (∀ f, van f → MvPolynomial.eval (pt g) f = 0) → g ∈ G) ∧
      (∀ N : Subgroup G, N.Normal → (∀ g ∈ N, (g.val.val-1)^m = 0) → N = ⊥) ∧
      (∀ a : X, ∃ e : Fin m → ℤ, ∀ j, a j = ∑ i, e i * w i j) ∧
      (∀ t, ∃ g ∈ G, g.val = T w t) ∧
      (∀ g ∈ G, (∀ t, Commute g.val (T w t)) → ∃ t, g.val = T w t) ∧
      (∀ a b : X, (a,b) ∈ D ↔ root a ∧ pair a b = 2 ∧
        ∃ g ∈ G, ∀ t, g.val * T w t * g.inv =
          T w (fun i => t i / ev t a ^ b i))
    ∀ (G : Subgroup (M n)ˣ) (w : Fin n → X) (D : Finset (X × X))
      (α : Γ →* MulAut G) (d : Γ →* (X ≃ₗ[ℤ] X))
      (F : Γ → Z n → MvPolynomial (Z n) k),
    0 < n → Finite ↥(α.range) → model G w D →
    (∀ g (x : G) j, MvPolynomial.eval (pt x.val) (F g j) = pt (α g x).val j) →
    (∀ g (x : G) t, x.val.val = T w t →
      (α g x).val.val = T (fun i => d g⁻¹ (w i)) t) →
    ∀ m : ℕ, Nat.card ↥(α.range) * n ≤ m →
    ∃ (H : Subgroup (M m)ˣ) (W : Fin m → X) (e : G ≃* H)
      (σ : Γ →* Equiv.Perm (Fin m)) (b : Γ → Fin n → Fin m)
      (A : M n →ₗ[k] M m),
    let outside := fun i j => ¬ ∃ g s t, i = b g s ∧ j = b g t
    model H W D ∧
    (∀ g h i j, b g i = b h j ↔ α g = α h ∧ i = j) ∧
    (∀ g h i, σ g (b h i) = b (g*h) i) ∧
    (∀ g i, W (b g i) = d g (w i)) ∧
    (∀ i, outside i i → W i = 0 ∧ ∀ g, σ g i = i) ∧
    (∀ g, (σ g = 1 ↔ α g = 1) ∧ ((∀ i, W (σ g i) = W i) ↔ d g = 1)) ∧
    (∀ x g i j, (e x).val.val (b g i) (b g j) = (α g⁻¹ x).val.val i j) ∧
    (∀ x i j, outside i j → (e x).val.val i j = (1 : M m) i j) ∧
    (∀ g x i j, (e (α g x)).val.val (σ g i) (σ g j) = (e x).val.val i j) ∧
    (∀ x t, (e x).val.val = T W t ↔ x.val.val = T w t) ∧
    (∀ i : Z m, ∃ f : MvPolynomial (Z n) k,
      ∀ x : G, pt (e x).val i = MvPolynomial.eval (pt x.val) f) ∧
    (integral G → (∀ g i, ∃ f : MvPolynomial (Z n) ℤ, ∀ x : G,
      pt (α g x).val i = MvPolynomial.eval₂ (Int.castRingHom k) (pt x.val) f) → integral H) ∧
    (∀ t i j, A t (b 1 i) (b 1 j) = t i j) ∧
    (∀ a y, pin H W a y ↔ ∃ t, pin G w a t ∧ y = A t) ∧
    (∀ t i j, outside i j → A t i j = 0) ∧
    ∀ a t, pin G w a t → ∀ g,
      (∀ i j, A t (b g i) (b g j) = diff (F g⁻¹ (true,i,j)) t) ∧
      ∀ i j, A (Matrix.of fun p q => diff (F g (true,p,q)) t) (σ g i) (σ g j) = A t i j) := by
  classical
  intro k Γ _ _ _ r n J X M Z pair ev T coord pt diff pin integral model G w D α d F hn hf hG hF ht m hm
  obtain ⟨hprime,hclosed,hred,hspan,htor,hcen,hroot⟩ := hG
  obtain ⟨σ,b,hb,hs,ho,hker⟩ := blocks α n m hn hf hm
  obtain ⟨W,hw,houtw,hk⟩ := makeWeights G w α d hspan
    (d_eq G w α d hspan htor ht) b σ hb hs ho
  obtain ⟨H,e,he,hout⟩ := realize G α b hb
  have hi : Function.Injective (b 1) := fun _ _ h => ((hb 1 1 _ _).mp h).2
  have h0 (i) : W (b 1 i) = w i := by rw [hw,map_one]; rfl
  have heq := equivariant G α b hb H e he hout σ hs
  have hit := torus G α b hb H e he hout w W d hw (fun i h => (houtw i h).1) ht
  have hp := point_proj G α b H e he
  have hpoly : ∀ i : Idx m, ∃ f : MvPolynomial (Idx n) k,
      ∀ x : G, point (e x).val i = MvPolynomial.eval (point x.val) f :=
    poly_map G α b H e he hout (RingHom.id k) (fun g i => ⟨F g i, fun x => (hF g x i).symm⟩)
  obtain ⟨P,hP,hid,hzero⟩ := specialPoly G α b hb H e he hout hpoly
  have hpin := pins G H w W e P (b 1) h0 htor hit hP hp hid
  have oldnew (a : Fin r → ℤ) :
      (a ≠ 0 ∧ ∃ t, pinning G w a t) ↔ (a ≠ 0 ∧ ∃ y, pinning H W a y) := by
    refine and_congr_right fun _ => ⟨?_,?_⟩
    · rintro ⟨t,ht'⟩
      exact ⟨deriv P t,(hpin a _).mpr ⟨t,ht',rfl⟩⟩
    · rintro ⟨y,hy⟩
      obtain ⟨t,ht',_⟩ := (hpin a y).mp hy
      exact ⟨t,ht'⟩
  have rest := model_torus G H e w W D (fun a => a ≠ 0 ∧ ∃ t, pinning G w a t)
    (fun a => a ≠ 0 ∧ ∃ y, pinning H W a y) (b 1) hi h0 hit hspan htor hcen hroot oldnew
  refine ⟨H,W,e,σ,b,deriv P,?_⟩
  intro outside
  refine ⟨?_,hb,hs,hw,houtw,fun g => ⟨hker g,hk g⟩,he,hout,heq,hit,hpoly,?_,hid,hpin,hzero,?_⟩
  · exact ⟨prime_transfer G H e P hP hprime,
      closed_transfer G H e (b 1) hp (RingHom.id k) hclosed hpoly,
      radical G α b hb H e he hout hred,rest⟩
  · rintro ⟨S,hS⟩ hz
    have ci : closedG G (Int.castRingHom k) := by
      intro x hx
      exact (hS x).mpr fun f hf => hx f (fun y hy => (hS y).mp hy f hf)
    have ch := closed_transfer G H e (b 1) hp (Int.castRingHom k) ci
      (poly_map G α b H e he hout (Int.castRingHom k) hz)
    exact ⟨{f | vset H (Int.castRingHom k) f},
      fun y => ⟨fun hy f hv => hv _ hy, fun h => ch y h⟩⟩
  · intro a t ht' g
    exact jet_last G α b H e P F σ he hP hF heq t (ptan (a:=a) (w:=w) ht') g
