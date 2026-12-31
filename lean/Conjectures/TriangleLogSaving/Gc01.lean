import Mathlib
open Finset
namespace SparseShifts

private abbrev Sig := ℤ →₀ ℝ
private def size (g : Sig) := g.support.card
private noncomputable def tr (d : ℤ) (g : Sig) : Sig := Finsupp.equivMapDomain (Equiv.addRight d) g
private noncomputable def tri (d : ℤ) (g : Sig) : Sig := tr (-d) g - g + tr d g
private noncomputable def op (R : ℕ) (q : ℤ) : ℕ → ℕ → Sig → Sig
  | 0, _, g => tr q g + tr (-q) g
  | k+1, l, g => op R q k (l+1) (tri (2*(R:ℤ)^l) g)

@[simp] private theorem tr_val (d z : ℤ) (g : Sig) : tr d g z = g (z-d) := by
  simp [tr,Finsupp.equivMapDomain_apply,sub_eq_add_neg]

@[simp] private theorem tr_size (d : ℤ) (g : Sig) : size (tr d g) = size g := by
  have he : (tr d g).support = g.support.image (fun z => z+d) := by
    ext x
    simp only [Finsupp.mem_support_iff,tr_val,mem_image]
    exact ⟨fun h => ⟨x-d,h,by omega⟩,fun ⟨z,hz,h⟩ => by rwa [show x-d = z by omega]⟩
  unfold size
  rw [he,card_image_of_injective _ (fun a b h => add_right_cancel h)]

private theorem add_size (f g : Sig) : size (f+g) ≤ size f + size g :=
  (card_le_card Finsupp.support_add).trans (card_union_le _ _)

private theorem sub_size (f g : Sig) : size (f-g) ≤ size f + size g :=
  (card_le_card Finsupp.support_sub).trans (card_union_le _ _)

private theorem nonzero (g : Sig) : g ≠ 0 ↔ 0 < size g :=
  Finsupp.support_nonempty_iff.symm.trans card_pos.symm

private theorem tri_size (d : ℤ) (g : Sig) : size (tri d g) ≤ 3*size g := by
  unfold tri
  have ha := add_size (tr (-d) g-g) (tr d g)
  have hs := sub_size (tr (-d) g) g
  rw [tr_size] at ha hs
  omega

private theorem op_tr (R k l : ℕ) (q d : ℤ) (g : Sig) :
    op R q k l (tr d g) = tr d (op R q k l g) := by
  induction k generalizing l g with
  | zero =>
    ext z
    simp only [op,Finsupp.add_apply,tr_val]
    rw [sub_right_comm z q d, sub_right_comm z (-q) d]
  | succ k ih =>
    have h (u : ℤ) : tri u (tr d g) = tr d (tri u g) := by
      ext z
      simp only [tri,Finsupp.add_apply,Finsupp.sub_apply,tr_val]
      rw [sub_right_comm z u d, sub_right_comm z (-u) d]
    rw [op,h,ih,op]

private theorem op_add (R k l : ℕ) (q : ℤ) (g h : Sig) :
    op R q k l (g+h) = op R q k l g + op R q k l h := by
  induction k generalizing l g h with
  | zero =>
    ext z
    simp only [op,Finsupp.add_apply,tr_val]
    ring
  | succ k ih =>
    have e (u : ℤ) : tri u (g+h) = tri u g + tri u h := by
      ext z
      simp only [tri,Finsupp.add_apply,Finsupp.sub_apply,tr_val]
      ring
    rw [op,e,ih,op,op]

private theorem op_sub (R k l : ℕ) (q : ℤ) (g h : Sig) :
    op R q k l (g-h) = op R q k l g - op R q k l h := by
  rw [eq_sub_iff_add_eq,← op_add,sub_add_cancel]

private theorem double_ne {d : ℤ} (hd : 0 < d) {g : Sig} (hg : g ≠ 0) :
    g + tr d g ≠ 0 := by
  have hn := Finsupp.support_nonempty_iff.mpr hg
  let x := g.support.min' hn
  have hx : x ∈ g.support := min'_mem _ _
  have hz : x-d ∉ g.support := fun h => (not_le_of_gt (sub_lt_self x hd)) (min'_le _ _ h)
  intro he
  have h := DFunLike.congr_fun he x
  simp [Finsupp.notMem_support_iff.mp hz] at h
  exact Finsupp.mem_support_iff.mp hx h

private theorem upper (R : ℕ) (hR : 0 < R) (q : ℤ) (k l j : ℕ) (hj : j ≤ k) :
    ∃ g : Sig, g ≠ 0 ∧ size g ≤ 2^j ∧ size (op R q k l g) ≤ 2^(j+1)*3^(k-j) := by
  induction k generalizing l j with
  | zero =>
    have : j = 0 := by omega
    subst j
    let g : Sig := Finsupp.single 0 1
    have hg : size g = 1 := by simp [size,g]
    refine ⟨g,(nonzero _).mpr (by omega),by simp [hg],?_⟩
    rw [op]
    refine (add_size _ _).trans ?_
    simp [hg]
  | succ k ih =>
    let d := 2*(R:ℤ)^l
    have hd : 0 < d := by unfold d; positivity
    cases j with
    | zero =>
      obtain ⟨g,hg,hg',h⟩ := ih (l+1) 0 (Nat.zero_le _)
      refine ⟨g,hg,hg',?_⟩
      have he : op R q (k+1) l g = tri d (op R q k (l+1) g) := by
        rw [op]
        unfold tri
        rw [op_add,op_sub,op_tr,op_tr]
      rw [he,Nat.sub_zero,pow_succ 3]
      rw [Nat.sub_zero] at h
      exact (tri_size _ _).trans (by nlinarith)
    | succ j =>
      obtain ⟨g,hg,hg',h⟩ := ih (l+1) j (by omega)
      refine ⟨g+tr d g,double_ne hd hg, (add_size _ _).trans ?_,?_⟩
      · rw [tr_size,pow_succ]
        omega
      have he : tri d (g + tr d g) = tr (-d) g + tr (d+d) g := by
        ext z
        simp only [tri,Finsupp.add_apply,Finsupp.sub_apply,tr_val]
        rw [show z- -d-d = z by omega,show z-d-d = z-(d+d) by omega]
        ring
      change size (op R q k (l+1) (tri d (g + tr d g))) ≤ _
      rw [he,op_add,op_tr,op_tr]
      refine (add_size _ _).trans ?_
      rw [tr_size,tr_size,Nat.succ_sub_succ_eq_sub,pow_succ 2 (j+1)]
      nlinarith

section
variable {M : ℕ}

private noncomputable def cut (r : ZMod M) (g : Sig) := g.filter (fun x : ℤ => (x : ZMod M) = r)

private theorem cut_add (r : ZMod M) (g h : Sig) : cut r (g+h) = cut r g + cut r h :=
  Finsupp.filter_add

private theorem cut_sub (r : ZMod M) (g h : Sig) : cut r (g-h) = cut r g - cut r h :=
  Finsupp.filter_sub _ _ _

private theorem cut_tr (r : ZMod M) (g : Sig) (d : ℤ) :
    cut r (tr d g) = tr d (cut (r-(d : ZMod M)) g) := by
  ext z
  simp [cut,Finsupp.filter_apply]

private theorem cut_fixed (r : ZMod M) (g : Sig) (d : ℤ) (h : (d : ZMod M) = 0) :
    cut r (tr d g) = tr d (cut r g) := by rw [cut_tr,h,sub_zero]

private theorem cut_op (r : ZMod M) (R k l : ℕ) (q : ℤ) (g : Sig)
    (hq : (q : ZMod M) = 0) (hR : (R : ZMod M)^l = 0) :
    cut r (op R q k l g) = op R q k l (cut r g) := by
  induction k generalizing l g with
  | zero =>
    rw [op,cut_add,cut_fixed _ _ _ hq,cut_fixed _ _ _ (by simp [hq]),op]
  | succ k ih =>
    have hd : ((2*(R:ℤ)^l : ℤ) : ZMod M) = 0 := by simp [hR]
    simp only [op]
    rw [ih _ _ (by rw [pow_succ,hR,zero_mul])]
    unfold tri
    rw [cut_add,cut_sub,cut_fixed _ _ _ (by rw [Int.cast_neg,hd,neg_zero]),cut_fixed _ _ _ hd]

private theorem cut_tri {d : ℤ} {u : ZMod M} (hu : (d : ZMod M) = u) (r : ZMod M) (g : Sig) :
    cut r (tri d g) = tr (-d) (cut (r+u) g) - cut r g + tr d (cut (r-u) g) := by
  simp only [tri,cut_add,cut_sub,cut_tr,Int.cast_neg,hu,sub_neg_eq_add]

private theorem disj (g : Sig) {a b : ZMod M} (h : a ≠ b) :
    Disjoint (cut a g).support (cut b g).support := by
  simp only [cut,Finsupp.support_filter,disjoint_left,mem_filter]
  exact fun _ h1 h2 => h (h1.2.symm.trans h2.2)

private theorem sub (r : ZMod M) (g : Sig) : (cut r g).support ⊆ g.support := by
  rw [cut,Finsupp.support_filter]
  exact filter_subset _ _

private theorem two (g : Sig) {a b : ZMod M} (h : a ≠ b) :
    size (cut a g) + size (cut b g) ≤ size g := by
  unfold size
  rw [← card_union_of_disjoint (disj g h)]
  exact card_le_card (union_subset (sub _ _) (sub _ _))

private theorem three (g : Sig) {a b c : ZMod M} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    size (cut a g) + size (cut b g) + size (cut c g) ≤ size g := by
  unfold size
  rw [← card_union_of_disjoint (disj g hab),← card_union_of_disjoint
    (disjoint_union_left.mpr ⟨disj g hac,disj g hbc⟩)]
  exact card_le_card (union_subset (union_subset (sub _ _) (sub _ _)) (sub _ _))

private theorem small (g : Sig) {d : ℤ} {u : ZMod M} (hu : (d : ZMod M) = u)
    {r : ZMod M} (ne : u ≠ 0)
    (hm : size g < 2*size (cut r g)) (hz : cut (r-u) g = 0) :
    cut r (tri d g) ≠ 0 ∧ size (cut r (tri d g)) ≤ size g := by
  have hd := two g (show r+u ≠ r by simpa using ne)
  rw [cut_tri hu,hz,show tr d 0 = 0 by ext; simp,add_zero]
  constructor
  · intro he
    have eq := congrArg size (sub_eq_zero.mp he)
    rw [tr_size] at eq
    omega
  exact (sub_size _ _).trans (by rw [tr_size];exact hd)

end

private theorem gap {A : Type} [AddCommGroup A] (S : Finset A) (hs : S.Nonempty)
    (u : A) (h : ∀ i j : ℕ, i ≤ 2*S.card+1 → j ≤ 2*S.card+1 →
      i • u = j • u → i = j) :
    ∃ r ∈ S, r+u ∉ S ∧ r+u+u ∉ S := by
  classical
  by_contra! hm
  obtain ⟨x,hx⟩ := hs
  have step (a : A) (ha : a ∈ S) : a+u ∈ S ∨ a+u+u ∈ S :=
    or_iff_not_imp_left.mpr (hm a ha)
  have alt (n : ℕ) : x+(2*n) • u ∈ S ∨ x+(2*n+1) • u ∈ S := by
    induction n with
    | zero => left; simpa using hx
    | succ n ih =>
      rw [show 2*(n+1) = 2*n+1+1 by omega]
      rcases ih with hl|hr
      · rcases step _ hl with h1|h2
        · simpa only [add_smul,one_smul,← add_assoc] using step _ h1
        left
        simpa only [add_smul,one_smul,← add_assoc] using h2
      simpa only [add_smul,one_smul,← add_assoc] using step _ hr
  have aux (n : ℕ) : ∃ i : ℕ, 2*n ≤ i ∧ i ≤ 2*n+1 ∧ x+i • u ∈ S := by
    rcases alt n with h1|h1
    · exact ⟨2*n,le_rfl,by omega,h1⟩
    exact ⟨2*n+1,by omega,le_rfl,h1⟩
  choose p hp hl hpS using aux
  have hc : (range (S.card+1)).card ≤ S.card := by
    refine card_le_card_of_injOn (fun i => x+p i • u) (fun i _ => hpS i) ?_
    intro i hi j hj he
    have hi' := mem_range.mp hi
    have hj' := mem_range.mp hj
    have a := hp i
    have b := hp j
    have c := hl i
    have d := hl j
    have eq := h (p i) (p j) (by omega) (by omega) (add_left_cancel he)
    omega
  rw [card_range] at hc
  omega

private theorem direction {R l : ℕ} (hR : 0 < R) {b : ℕ} (hb : 2*b < R) :
    ∀ i j : ℕ, i ≤ b → j ≤ b →
    i • ((2*(R:ℤ)^l : ℤ) : ZMod (R^(l+1))) =
    j • ((2*(R:ℤ)^l : ℤ) : ZMod (R^(l+1))) → i = j := by
  have nz (n : ℕ) (hn : n ≤ b)
      (he : n • ((2*(R:ℤ)^l : ℤ) : ZMod (R^(l+1))) = 0) : n = 0 := by
    have hz : (((R^l*(2*n) : ℕ) : ℤ) : ZMod (R^(l+1))) = 0 := by
      rw [nsmul_eq_mul] at he
      push_cast at he ⊢
      convert he using 1
      ring
    have hd := Int.natCast_dvd_natCast.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz)
    rw [pow_succ] at hd
    have h := Nat.dvd_of_mul_dvd_mul_left (pow_pos hR _) hd
    by_contra h'
    have := Nat.le_of_dvd (by omega : 0 < 2*n) h
    omega
  intro i j hi hj he
  rcases le_total i j with hl|hl
  · have hz := nz (j-i) (by omega) (by rw [nsmul_eq_mul,Nat.cast_sub hl,sub_mul,← nsmul_eq_mul,← nsmul_eq_mul,he,sub_self])
    omega
  have hz := nz (i-j) (by omega) (by rw [nsmul_eq_mul,Nat.cast_sub hl,sub_mul,← nsmul_eq_mul,← nsmul_eq_mul,he,sub_self])
  omega

private theorem edge {M : ℕ} {d : ℤ} {u : ZMod M} (hu : (d : ZMod M) = u)
    (g : Sig) (r : ZMod M) (h1 : cut (r+u) g = 0) (h2 : cut (r+u+u) g = 0) :
    cut (r+u) (tri d g) = tr d (cut r g) := by
  rw [cut_tri hu,h1,h2,add_sub_cancel_right,show tr (-d) 0 = 0 by ext; simp,sub_zero,zero_add]

private theorem tri_neg (d : ℤ) (g : Sig) : tri (-d) g = tri d g := by
  unfold tri
  rw [neg_neg]
  abel

private theorem split_rows {M : ℕ} {d : ℤ} {u : ZMod M} (hu : (d : ZMod M) = u)
    (g : Sig) (hn : g ≠ 0)
    (h : ∀ i j : ℕ, i ≤ 2*size g+1 → j ≤ 2*size g+1 → i • u = j • u → i = j) :
    let w := fun r : ZMod M => cut r (tri d g)
    ∃ a b : ZMod M, a ≠ b ∧
      (w a ≠ 0 ∧ size (w a) ≤ size g) ∧
      (w b ≠ 0 ∧ size (w b) ≤ size g) ∧
      ((2*size (w a) ≤ size g ∧ 2*size (w b) ≤ size g) ∨
        ∃ c, a ≠ c ∧ b ≠ c ∧ w c ≠ 0 ∧ size (w c) ≤ size g) := by
  intro w
  let S := g.support.image (fun x : ℤ => (x : ZMod M))
  have hS (r : ZMod M) : r ∈ S ↔ cut r g ≠ 0 := by
    rw [← Finsupp.support_nonempty_iff,cut,Finsupp.support_filter,filter_nonempty_iff]
    exact mem_image
  have hs : S.Nonempty := (Finsupp.support_nonempty_iff.mpr hn).image _
  have hc : S.card ≤ size g := card_image_le
  have un : u ≠ 0 := by
    intro e
    have := h 0 1 (by omega) (by omega) (by simp [e])
    omega
  obtain ⟨x,hx,hx1,hx2⟩ := gap S hs u (fun i j hi hj => h i j (by omega) (by omega))
  obtain ⟨y,hy,hy1,hy2⟩ := gap S hs (-u) (by
    intro i j hi hj he
    rw [smul_neg,smul_neg,neg_inj] at he
    exact h _ _ (by omega) (by omega) he)
  have hne : x+u ≠ y+ -u := fun e => hx2 (by rwa [e,neg_add_cancel_right])
  have hu' : ((-d : ℤ) : ZMod M) = -u := by rw [Int.cast_neg,hu]
  have e0 {r} (hr : r ∉ S) : cut r g = 0 := by simpa [hS] using hr
  have ex : size (w (x+u)) = size (cut x g) := by
    unfold w
    rw [edge hu g x (e0 hx1) (e0 hx2),tr_size]
  have ey : size (w (y+ -u)) = size (cut y g) := by
    unfold w
    rw [← tri_neg,edge hu' g y (e0 hy1) (e0 hy2),tr_size]
  refine ⟨x+u,y+ -u,hne,⟨(nonzero _).mpr (by rw [ex];exact (nonzero _).mp ((hS _).mp hx)),
    ex.le.trans (card_le_card (sub _ _))⟩,⟨(nonzero _).mpr (by rw [ey];exact (nonzero _).mp ((hS _).mp hy)), ey.le.trans (card_le_card (sub _ _))⟩,?_⟩
  by_cases hxy : 2*size (cut x g) ≤ size g ∧ 2*size (cut y g) ≤ size g
  · exact .inl (by rwa [ex,ey])
  right
  push Not at hxy
  by_cases ha : 2*size (cut x g) ≤ size g
  · refine ⟨y,fun e => hx1 (e.symm ▸ hy),fun e => hy1 (e.symm ▸ hy),?_⟩
    exact small g hu un (hxy ha) (by rw [sub_eq_add_neg];exact e0 hy1)
  refine ⟨x,fun e => hx1 (e.symm ▸ hx),fun e => hy1 (e.symm ▸ hx),?_⟩
  unfold w
  rw [← tri_neg]
  exact small g hu' (neg_ne_zero.mpr un) (lt_of_not_ge ha) (by rw [sub_neg_eq_add];exact e0 hx1)

private def bound (k j : ℕ) : ℕ := 2^(min k j+1)*3^(k-j)

private theorem grow (k j : ℕ) : bound (k+1) j ≤ 3*bound k j := by
  unfold bound
  by_cases h : j ≤ k
  · rw [min_eq_right (by omega : j ≤ k+1),min_eq_right h,
      show k+1-j = k-j+1 by omega,pow_succ 3]
    exact le_of_eq (by ring)
  rw [min_eq_left (by omega : k+1 ≤ j),min_eq_left (by omega : k ≤ j),
    show k+1-j = 0 by omega,show k-j = 0 by omega,pow_succ 2 (k+1)]
  omega

private theorem shrink (k j : ℕ) : bound (k+1) (j+1) = 2 * bound k j := by
  unfold bound
  rw [show min (k+1) (j+1) = min k j + 1 by omega, Nat.succ_sub_succ_eq_sub,
      pow_succ 2 (min k j+1)]
  ring

private theorem base_size (q : ℤ) (hq : 0 < q) (g : Sig) (hg : g ≠ 0) :
    2 ≤ size (tr q g + tr (-q) g) := by
  have hn := Finsupp.support_nonempty_iff.mpr hg
  let x := g.support.min' hn
  let y := g.support.max' hn
  have hx : x ∈ g.support := min'_mem _ _
  have hy : y ∈ g.support := max'_mem _ _
  have hxy : x ≤ y := min'_le _ _ hy
  have hz : x-q-q ∉ g.support := fun h => by have : x ≤ x-q-q := min'_le _ _ h;omega
  have hw : y+q- -q ∉ g.support := fun h => by have : y+q- -q ≤ y := le_max' _ _ h;omega
  have H : ({x-q,y+q} : Finset ℤ) ⊆ (tr q g + tr (-q) g).support := by
    intro z hz'
    rw [Finsupp.mem_support_iff,Finsupp.add_apply,tr_val,tr_val]
    rcases mem_insert.mp hz' with rfl | he
    · rw [Finsupp.notMem_support_iff.mp hz,show x-q- -q = x by omega,zero_add]
      exact Finsupp.mem_support_iff.mp hx
    rw [mem_singleton.mp he,Finsupp.notMem_support_iff.mp hw,add_sub_cancel_right,add_zero]
    exact Finsupp.mem_support_iff.mp hy
  have h := card_le_card H
  rwa [card_pair (by omega : x-q ≠ y+q)] at h

private theorem lower (R k l j e : ℕ) (hR : 4 * 2^(j+1) + 2 ≤ R) (he : l+k ≤ e)
    (g : Sig) (hg : g ≠ 0) (hm : size g < 2^(j+1)) :
    bound k j ≤ size (op R ((R:ℤ)^e) k l g) := by
  have hr : 0 < R := by omega
  induction k generalizing l j g with
  | zero =>
    rw [op]
    simpa [bound] using base_size ((R:ℤ)^e) (by positivity) g hg
  | succ k ih =>
    let M := R^(l+1)
    let d := 2*(R:ℤ)^l
    let u : ZMod M := (d : ZMod M)
    have hc : 2*(2*size g+1) < R := by omega
    obtain ⟨a,b,hab,⟨ha,ha'⟩,⟨hb,hb'⟩,hs⟩ := split_rows (d := d) (u := u) rfl g hg
      (direction hr hc)
    let f := op R ((R:ℤ)^e) (k+1) l g
    have he' : l+1+k ≤ e := by omega
    have hz : (R : ZMod M)^(l+1) = 0 := by
      rw [← Nat.cast_pow]
      exact ZMod.natCast_self M
    have hq : (((R:ℤ)^e : ℤ) : ZMod M) = 0 := by
      rw [Int.cast_pow,Int.cast_natCast]
      exact pow_eq_zero_of_le (by omega : l+1 ≤ e) hz
    have H (r : ZMod M) (hn : cut r (tri d g) ≠ 0)
        (i : ℕ) (hi : i ≤ j) (hm' : size (cut r (tri d g)) < 2^(i+1)) :
        bound k i ≤ size (cut r f) := by
      have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.add_le_add_right hi 1)
      unfold f
      rw [op,cut_op r R k (l+1) _ _ hq hz]
      exact ih (l+1) i (by omega) he' _ hn hm'
    rcases hs with hs|⟨c,hac,hbc,hc,hc'⟩
    · have ht := two f hab
      cases j with
      | zero =>
        have hpos := (nonzero _).mp ha
        have := hs.1
        norm_num at hm
        omega
      | succ j =>
        obtain ⟨hs1,hs2⟩ := hs
        dsimp only at hs1 hs2
        rw [pow_succ 2 (j+1)] at hm
        have A := H a ha j (by omega) (by omega)
        have B := H b hb j (by omega) (by omega)
        rw [shrink]
        exact le_trans (by omega) ht
    have ht := three f hab hac hbc
    have A := H a ha j le_rfl (ha'.trans_lt hm)
    have B := H b hb j le_rfl (hb'.trans_lt hm)
    have C := H c hc j le_rfl (hc'.trans_lt hm)
    exact (grow k j).trans (le_trans (by omega) ht)

private def pos (R l : ℕ) {k : ℕ} (a : Fin k → Fin 3) : ℤ :=
  ∑ j : Fin k, (((a j).val:ℤ)-1)*2*(R:ℤ)^(l+j.val)

private noncomputable def sign {k : ℕ} (a : Fin k → Fin 3) : ℝ :=
  ∏ j : Fin k, if (a j).val = 1 then (-1:ℝ) else 1

private theorem expand (R k l : ℕ) (q : ℤ) (g : Sig) (z : ℤ) :
    op R q k l g z =
      ∑ a : Fin k → Fin 3, sign a * (g (z - pos R l a - q) + g (z - pos R l a + q)) := by
  induction k generalizing l g with
  | zero => simp [op,pos,sign]
  | succ k ih =>
    let e := Fin.consEquiv (fun _ : Fin (k+1) => Fin 3)
    have eq (x : Fin 3) (a : Fin k → Fin 3) : pos R l (e (x,a)) =
        ((x.val:ℤ)-1)*2*(R:ℤ)^l + pos R (l+1) a := by
      unfold pos
      rw [Fin.sum_univ_succ]
      simp only [e,Fin.consEquiv_apply,Fin.cons_zero,Fin.cons_succ,Fin.val_zero,
        Nat.add_zero,Fin.val_succ]
      congr 1
      refine sum_congr rfl fun j _ => ?_
      rw [show l+(j.val+1) = l+1+j.val by omega]
    have es (x : Fin 3) (a : Fin k → Fin 3) : sign (e (x,a)) =
        (if x.val = 1 then (-1:ℝ) else 1) * sign a := by
      unfold sign
      rw [Fin.prod_univ_succ]
      simp only [e,Fin.consEquiv_apply,Fin.cons_zero,Fin.cons_succ]
    rw [op,ih,← e.sum_comp (fun a => sign a * (g (z - pos R l a - q) +
      g (z - pos R l a + q))),Fintype.sum_prod_type_right]
    refine sum_congr rfl fun a _ => ?_
    rw [Fin.sum_univ_three]
    simp only [eq,es,tri,Finsupp.sub_apply,Finsupp.add_apply,tr_val]
    norm_num
    ring_nf
end SparseShifts
open SparseShifts
set_option maxHeartbeats 1000000 in

theorem Conjectures.TriangleLogSaving.Gc01 : (open scoped Classical in
∀ k R : ℕ, 0 < k → 200 * 3^k ≤ R →
let h := fun (i : ℕ) (g : ℤ →₀ ℝ) (z : ℤ) =>
 ∑ a : Fin k → Fin 3,
   let d := ∑ j : Fin k, (((a j).val:ℤ)-1)*2*(R:ℤ)^(i*k+j.val)
   let q := (R:ℤ)^(3*k+i)
   (∏ j : Fin k, if (a j).val = 1 then (-1:ℝ) else 1) * (g (z-d-q) + g (z-d+q))
∀ i j m : ℕ, i < 3 → j ≤ k → 2^j ≤ m → m < 2^(j+1) →
∀ b : ℕ, (∃ f g : ℤ →₀ ℝ, g ≠ 0 ∧ g.support.card ≤ m ∧ f.support.card ≤ b ∧
 ∀ z : ℤ, f z = h i g z) ↔ 2^(j+1)*3^(k-j) ≤ b) := by
  classical
  intro k R _ hR h i j m hi hj hmin hmax b
  have hr : 0 < R := lt_of_lt_of_le (by positivity) hR
  have hr' : 4 * 2^(j+1) + 2 ≤ R := by
    have h1 := Nat.pow_le_pow_right (by decide : 0 < 2) hj
    have h2 : 2^k ≤ 3^k := Nat.pow_le_pow_left (by decide) k
    have h3 : 0 < 3^k := by positivity
    rw [pow_succ]
    omega
  have he : i*k+k ≤ 3*k+i := by
    have := Nat.mul_le_mul_right k (show i ≤ 2 by omega)
    omega
  have hh (g : Sig) (z : ℤ) : op R ((R:ℤ)^(3*k+i)) k (i*k) g z = h i g z :=
    expand R k (i*k) ((R:ℤ)^(3*k+i)) g z
  constructor
  · rintro ⟨f,g,hg,hs,hf,hfg⟩
    have eq : op R ((R:ℤ)^(3*k+i)) k (i*k) g = f :=
      Finsupp.ext fun z => (hh g z).trans (hfg z).symm
    have lb := lower R k (i*k) j (3*k+i) hr' he g hg (hs.trans_lt hmax)
    rw [eq,bound,min_eq_right hj] at lb
    exact lb.trans hf
  intro hb
  obtain ⟨g,hg,hs,hf⟩ := upper R hr ((R:ℤ)^(3*k+i)) k (i*k) j hj
  exact ⟨_,g,hg,hs.trans hmin,hf.trans hb,hh g⟩
