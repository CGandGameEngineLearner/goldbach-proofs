import Mathlib

namespace DP439

theorem add {n : ℕ} (x y : Equiv.Perm (Fin n))
    (h : ∀ i j, i < j → y j < y i → x (y j) < x (y i)) :
    let len := fun w : Equiv.Perm (Fin n) =>
      Nat.card {p : Fin n × Fin n // p.1 < p.2 ∧ w p.2 < w p.1}
    len (x*y) = len x + len y := by
  classical
  let inv (w : Equiv.Perm (Fin n)) (p : Fin n × Fin n) := p.1 < p.2 ∧ w p.2 < w p.1
  let A (p : Fin n × Fin n) := inv x (y p.1, y p.2)
  have he : inv (x*y) = fun p => A p ∨ inv y p := by
    funext p
    obtain ⟨i,j⟩ := p
    apply propext
    change i < j ∧ x (y j) < x (y i) ↔
      (y i < y j ∧ x (y j) < x (y i)) ∨ (i < j ∧ y j < y i)
    constructor
    · rintro ⟨hij, hxy⟩
      rcases lt_or_gt_of_ne (y.injective.ne hij.ne) with hl|hr
      · exact .inl ⟨hl,hxy⟩
      · exact .inr ⟨hij,hr⟩
    · rintro (⟨hl,hxy⟩|⟨hij,hr⟩)
      · refine ⟨?_, hxy⟩
        rcases lt_or_gt_of_ne (ne_of_apply_ne y hl.ne) with hij|hji
        · exact hij
        · exact (hxy.not_gt (h j i hji hl)).elim
      · exact ⟨hij,h i j hij hr⟩
  have hd : Disjoint A (inv y) := by
    intro f hf hg p hp
    exact (hf p hp).1.not_gt (hg p hp).2
  have e : {p // A p} ≃ {p // inv x p} :=
    Equiv.subtypeEquiv (Equiv.prodCongr y y) (fun _ => Iff.rfl)
  change Nat.card {p // inv (x*y) p} = Nat.card {p // inv x p} + Nat.card {p // inv y p}
  rw [he, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_subtype_or_disjoint A (inv y) hd, Fintype.card_congr e]

end DP439

namespace DP439

theorem sort {n r : ℕ} (b : Fin n → Fin r) (x : Equiv.Perm (Fin n)) :
    ∃! v : Equiv.Perm (Fin n), (∀ i, b (v i) = b i) ∧
      ∀ i j, i < j → b i = b j → (x * v⁻¹) i < (x * v⁻¹) j := by
  classical
  let F := fun t => {i : Fin n // b i = t}
  let J := fun t => {i : Fin n // b (x.symm i) = t}
  let e (t : Fin r) : F t ≃ J t := Equiv.subtypeEquiv x (by intro i; simp)
  let o (t : Fin r) : F t ≃o J t :=
    (Fintype.orderIsoFinOfCardEq (F t) rfl).symm.trans
      (Fintype.orderIsoFinOfCardEq (J t) (Fintype.card_congr (e t)).symm)
  let u (i : Fin n) := x.symm ((o (b i) ⟨i,rfl⟩).val)
  have hu (i : Fin n) : b (u i) = b i := (o (b i) ⟨i,rfl⟩).property
  have hv (t : Fin r) (i : F t) : x (u i.val) = (o t i).val := by
    obtain ⟨i,hi⟩ := i
    change b i = t at hi
    subst t
    exact x.apply_symm_apply _
  have hst (i j : Fin n) (h : i < j) (he : b i = b j) : x (u i) < x (u j) := by
    let a : F (b j) := ⟨i,he⟩
    let c : F (b j) := ⟨j,rfl⟩
    change x (u a.val) < x (u c.val)
    rw [hv, hv]
    exact (o _).strictMono (show a < c from h)
  have hinj : Function.Injective u := by
    intro i j h
    have hb : b i = b j := (hu i).symm.trans ((congrArg b h).trans (hu j))
    rcases lt_trichotomy i j with h'|h'|h'
    · exact ((hst i j h' hb).ne (congrArg x h)).elim
    · exact h'
    · exact ((hst j i h' hb.symm).ne (congrArg x h.symm)).elim
  let U : Equiv.Perm (Fin n) := Equiv.ofBijective u ⟨hinj,Finite.surjective_of_injective hinj⟩
  refine ⟨U.symm, ⟨fun i => ?_, hst⟩, ?_⟩
  · exact (hu (U.symm i)).symm.trans (congrArg b (U.apply_symm_apply i))
  rintro v ⟨hb,hv'⟩
  apply inv_injective
  change v⁻¹ = U
  apply Equiv.ext
  intro i
  apply x.injective
  let g (t : Fin r) : F t → J t := fun j => ⟨x (v.symm j.val), by
    rw [x.symm_apply_apply]
    exact (hb (v.symm j.val)).symm.trans ((congrArg b (v.apply_symm_apply j.val)).trans j.property)⟩
  have hg (t : Fin r) : StrictMono (g t) :=
    fun i j hij => hv' _ _ hij (i.property.trans j.property.symm)
  have ho (t : Fin r) : g t = o t := by
    apply (hg t).eq_of_range_eq (o t).strictMono
    rw [(o t).surjective.range_eq]
    apply Function.Surjective.range_eq
    intro y
    refine ⟨⟨v (x.symm y.val), (hb _).trans y.property⟩, Subtype.ext ?_⟩
    change x (v.symm (v (x.symm y.val))) = y.val
    rw [v.symm_apply_apply, x.apply_symm_apply]
  have h := congrArg Subtype.val (congrFun (ho (b i)) ⟨i,rfl⟩)
  exact h.trans (hv (b i) ⟨i,rfl⟩).symm

end DP439

namespace DP439

theorem mono {n r s : ℕ} (b : Fin n → Fin s) (f g : Fin n → Fin r)
    (hf : ∀ i j, i < j → b i = b j → f i ≤ f j)
    (hg : ∀ i j, i < j → b i = b j → g i ≤ g j)
    (hc : ∀ i j, Nat.card {k : Fin n // f k = i ∧ b k = j} =
      Nat.card {k : Fin n // g k = i ∧ b k = j}) : f = g := by
  by_contra h
  let S := Finset.univ.filter (fun k => f k ≠ g k)
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  have hs : S.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  let k := S.min' hs
  have hk : f k ≠ g k := (Finset.mem_filter.mp (S.min'_mem hs)).2
  have he (j : Fin n) (hj : j < k) : f j = g j := by
    by_contra hne
    exact hj.not_ge (S.min'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩))
  have aux (u v : Fin n → Fin r) (hv : ∀ i j, i < j → b i = b j → v i ≤ v j)
      (hp : ∀ j, j < k → u j = v j) (hlt : u k < v k) :
      Nat.card {j : Fin n // v j = u k ∧ b j = b k} <
      Nat.card {j : Fin n // u j = u k ∧ b j = b k} := by
    simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
    apply Finset.card_lt_card
    constructor
    · intro j hj
      obtain ⟨hj, hjv, hjb⟩ := Finset.mem_filter.mp hj
      have hjk : j < k := by
        rcases lt_trichotomy j k with ht | rfl | ht
        · exact ht
        · exact False.elim (hlt.ne hjv.symm)
        · exact False.elim (hlt.not_ge ((hv k j ht hjb.symm).trans_eq hjv))
      exact Finset.mem_filter.mpr ⟨hj, (hp j hjk).trans hjv, hjb⟩
    · intro hsub
      exact hlt.ne ((Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr
        ⟨Finset.mem_univ k, rfl, rfl⟩))).2.1.symm)
  rcases lt_or_gt_of_ne hk with hlt | hgt
  · exact (aux f g hg he hlt).ne (hc _ _).symm
  · exact (aux g f hf (fun j hj => (he j hj).symm) hgt).ne (hc _ _)

end DP439

theorem Conjectures.Liuxiv.V1DoubleParabolicLength : (∀ (n r s : ℕ) (a : Fin n → Fin r) (b : Fin n → Fin s),
  Monotone a → Monotone b →
  let W := Equiv.Perm (Fin n)
  let len := fun w : W => Nat.card {p : Fin n × Fin n // p.1 < p.2 ∧ w p.2 < w p.1}
  let L := fun u : W => ∀ i, a (u i) = a i
  let R := fun v : W => ∀ i, b (v i) = b i
  let table := fun (w : W) (i : Fin r) (j : Fin s) =>
    Nat.card {k : Fin n // a (w k) = i ∧ b k = j}
  let minimal := fun w : W =>
    (∀ i j, i < j → b i = b j → w i < w j) ∧
    (∀ i j, i < j → a i = a j → w.symm i < w.symm j)
  let rep := fun (w u : W) => L u ∧
    ∀ i j, i < j → a i = a j → b (w.symm i) = b (w.symm j) → u i < u j
  (∀ x : W, ∃! w : W, minimal w ∧ table w = table x) ∧
  ∀ w : W, minimal w →
    (∀ x : W, table x = table w ↔
      ∃! z : W × W, rep w z.1 ∧ R z.2 ∧ x = z.1 * w * z.2) ∧
    ∀ u v : W, rep w u → R v → len (u * w * v) = len u + len w + len v) := by
  classical
  intro n r s a b ha hb W len L R table minimal rep
  dsimp only [W] at *
  let ord (w : Equiv.Perm (Fin n)) := ∀ i j, i < j → b i = b j → w i < w j
  have eqtab (x y : Equiv.Perm (Fin n)) (h : ∀ i, a (x i) = a (y i)) : table x = table y := by
    funext i j
    simp only [table,h]
  have rt (x v : Equiv.Perm (Fin n)) (hv : R v) : table (x*v) = table x := by
    funext i j
    apply Nat.card_congr
    refine v.subtypeEquiv ?_
    intro k
    rw [hv k]; rfl
  have lef (u x : Equiv.Perm (Fin n)) (hu : L u) : table (u*x) = table x :=
    eqtab _ _ fun i => hu (x i)
  have same (x y : Equiv.Perm (Fin n)) (hx : ord x) (hy : ord y) (ht : table x = table y) :
      ∀ i, a (x i) = a (y i) := by
    have e := DP439.mono b (fun i => a (x i)) (fun i => a (y i))
      (fun i j h h' => ha (hx i j h h').le)
      (fun i j h h' => ha (hy i j h h').le)
      (fun i j => congrFun (congrFun ht i) j)
    exact congrFun e
  have pre (x : Equiv.Perm (Fin n)) : ∃ v : Equiv.Perm (Fin n), R v ∧ ord (x*v⁻¹) ∧ table (x*v⁻¹) = table x := by
    obtain ⟨v,⟨hv,he⟩,_⟩ := DP439.sort b x
    exact ⟨v,hv,he,rt _ _ (fun i => by exact ((hv (v⁻¹ i)).symm.trans (congrArg b (v.apply_symm_apply i))))⟩
  have pres (u : Equiv.Perm (Fin n)) (hu : L u) {i j} (h : a i < a j) : u i < u j :=
    ha.reflect_lt (by rwa [hu i,hu j])
  have sorted (w u : Equiv.Perm (Fin n)) (hw : minimal w) (hu : rep w u) : ord (u*w) := by
    intro i j hij h
    have hw' := hw.1 i j hij h
    rcases (ha hw'.le).eq_or_lt with he|he
    · exact hu.2 _ _ hw' he (by simpa using h)
    · exact pres u hu.1 he
  constructor
  · intro x
    obtain ⟨v,hv,hy,ht⟩ := pre x
    let y := x*v⁻¹
    obtain ⟨u,⟨hu,ho⟩,_⟩ := DP439.sort a y⁻¹
    let w := u*y
    have hw : ∀ i j, i < j → a i = a j → w.symm i < w.symm j := by
      change ∀ i j, i < j → a i = a j → w⁻¹ i < w⁻¹ j
      simpa only [w,mul_inv_rev] using ho
    have hw' : ord w := by
      intro i j h he
      rcases (ha (hy i j h he).le).eq_or_lt with hh|hh
      · by_contra! hh'
        have hji := hh'.lt_of_ne (fun e => h.ne (w.injective e.symm))
        have z := hw _ _ hji (by exact (hu (y j)).trans (hh.symm.trans (hu (y i)).symm))
        simp at z
        exact h.asymm z
      · exact pres u hu hh
    have htab : table w = table x := (lef u y hu).trans ht
    refine ⟨w,⟨⟨hw',hw⟩,htab⟩,?_⟩
    rintro z ⟨hz,htz⟩
    have hh := same z w hz.1 hw' (htz.trans htab.symm)
    have h1 : z * w⁻¹ = 1 := by
      let s := DP439.sort a w⁻¹
      apply s.unique
      · refine ⟨fun i => ?_,?_⟩
        · simpa using hh (w⁻¹ i)
        · rw [show w⁻¹ * (z * w⁻¹)⁻¹ = z⁻¹ by group]
          exact hz.2
      · refine ⟨fun _ => rfl,?_⟩
        rw [inv_one,mul_one]
        exact hw
    exact mul_inv_eq_one.mp h1
  · intro w hw
    constructor
    · intro x
      constructor
      · intro ht
        obtain ⟨v,hv,hy,he⟩ := pre x
        let y := x*v⁻¹
        let u := y*w⁻¹
        have hu : L u := by
          intro i
          exact (same _ _ hy hw.1 (he.trans ht) (w⁻¹ i)).trans (congrArg a (w.apply_symm_apply i))
        have hrep : rep w u := by
          refine ⟨hu,?_⟩
          intro i j h e g
          exact hy _ _ (hw.2 _ _ h e) g
        have e : x = u*w*v := by simp [u,y]
        refine ⟨(u,v),⟨hrep,hv,e⟩,?_⟩
        rintro ⟨s,t⟩ ⟨hs,hr,et⟩
        change x = s*w*t at et
        have htv : t = v := by
          apply (DP439.sort b x).unique
          · refine ⟨hr,?_⟩
            rw [et,mul_inv_cancel_right]
            exact sorted _ _ hw hs
          · exact ⟨hv,hy⟩
        subst t
        exact Prod.ext (mul_right_cancel (mul_right_cancel (et.symm.trans e))) rfl
      · rintro ⟨⟨u,v⟩,⟨hu,hv,rfl⟩,_⟩
        exact (rt _ _ hv).trans (lef u w hu.1)
    · intro u v hu hv
      have h1 : len (u*w) = len u + len w := by
        apply DP439.add
        intro i j hij h
        apply pres u hu.1
        exact (ha h.le).lt_of_ne fun e => hij.asymm (by simpa using hw.2 _ _ h e)
      have h2 : len (u*w*v) = len (u*w) + len v := by
        apply DP439.add
        intro i j hij h
        apply sorted _ _ hw hu _ _ h
        exact (hb h.le).antisymm (by rw [hv i,hv j]; exact hb hij.le)
      rw [h2,h1]

