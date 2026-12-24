import Conjectures.TriangleLogSaving.Ny04.Proj

namespace XFour.Projection
def radix : ℕ := 75557863725914323419136
private def drop (i p : ℕ) := p / radix^i

private lemma cut_mod (p i : ℕ) : cut p i = drop i p % radix := by
  unfold cut drop
  rw [Nat.shiftRight_eq_div_pow, Nat.pow_mul]
  rfl

private lemma splitLane (i p : ℕ) : drop i p = cut p i + radix * drop (i+1) p := by
  rw [cut_mod]
  unfold drop
  rw [pow_succ, ← Nat.div_div_eq_div_mul]
  exact (Nat.mod_add_div _ _).symm

def laneBound (i : ℕ) : Prop :=
  cut COFF i ≤ 4722366482869645213696 ∧
  cut C0 i ≤ 2097152 ∧
  cut C1 i ≤ 2097152 ∧
  cut C2 i ≤ 2097152 ∧
  cut C3 i ≤ 2097152 ∧
  cut C4 i ≤ 2097152 ∧
  cut C5 i ≤ 2097152 ∧
  cut C6 i ≤ 2097152 ∧
  cut C7 i ≤ 2097152

instance (i : ℕ) : Decidable (laneBound i) := by unfold laneBound; infer_instance

set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
private lemma laneOK : ∀ i : Fin 179, laneBound i.val := by decide +kernel

private lemma digLe (w i : ℕ) : dig w i ≤ 562949953421312 :=
  (Nat.mod_lt _ (by decide : 0 < 562949953421312)).le

set_option maxHeartbeats 3000000 in
private lemma evaLe (w i : ℕ) (hi : i < 179) :
    eva w (fun p => cut p i) < radix := by
  obtain ⟨ho,h0,h1,h2,h3,h4,h5,h6,h7⟩ := laneOK ⟨i,hi⟩
  have t0 := Nat.mul_le_mul (digLe w 0) h0
  have t1 := Nat.mul_le_mul (digLe w 1) h1
  have t2 := Nat.mul_le_mul (digLe w 2) h2
  have t3 := Nat.mul_le_mul (digLe w 3) h3
  have t4 := Nat.mul_le_mul (digLe w 4) h4
  have t5 := Nat.mul_le_mul (digLe w 5) h5
  have t6 := Nat.mul_le_mul (digLe w 6) h6
  have t7 := Nat.mul_le_mul (digLe w 7) h7
  simp only [eva, radix]
  change cut COFF i ≤ _ at ho
  change dig w 0 * cut C0 i ≤ _ at t0
  change dig w 1 * cut C1 i ≤ _ at t1
  change dig w 2 * cut C2 i ≤ _ at t2
  change dig w 3 * cut C3 i ≤ _ at t3
  change dig w 4 * cut C4 i ≤ _ at t4
  change dig w 5 * cut C5 i ≤ _ at t5
  change dig w 6 * cut C6 i ≤ _ at t6
  change dig w 7 * cut C7 i ≤ _ at t7
  omega

private lemma laneStep (w i : ℕ) :
    eva w (drop i) = eva w (fun p => cut p i) + radix * eva w (drop (i+1)) := by
  unfold eva
  rw [splitLane i COFF, splitLane i C0, splitLane i C1, splitLane i C2, splitLane i C3, splitLane i C4, splitLane i C5, splitLane i C6, splitLane i C7]
  ring

private lemma col_drop (w i : ℕ) (hi : i ≤ 179) :
    drop i (col w) = eva w (drop i) := by
  induction i with
  | zero => simp only [drop, pow_zero, Nat.div_one, col, eva, id_eq]
  | succ i ih =>
    have hi' : i < 179 := hi
    have e : drop (i+1) (col w) = drop i (col w) / radix := by
      unfold drop
      rw [pow_succ, Nat.div_div_eq_div_mul]
    rw [e, ih hi'.le, laneStep, Nat.add_mul_div_left _ _ (by decide : 0 < radix),
      Nat.div_eq_of_lt (evaLe w i hi'), zero_add]

lemma col_cut (w i : ℕ) (hi : i < 179) :
    cut (col w) i = eva w (fun p => cut p i) := by
  rw [cut_mod, col_drop w i hi.le, laneStep, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (evaLe w i hi)]

def laneValues (i : ℕ) : Prop :=
  (cut COFF i : ℤ) = 281474976710656 * (8388608 - (adj 171 i + adj 172 i + adj 173 i + adj 174 i + adj 175 i + adj 176 i + adj 177 i + adj 178 i)) ∧
  (cut C0 i : ℤ) = adj 171 i + 1048576 ∧
  (cut C1 i : ℤ) = adj 172 i + 1048576 ∧
  (cut C2 i : ℤ) = adj 173 i + 1048576 ∧
  (cut C3 i : ℤ) = adj 174 i + 1048576 ∧
  (cut C4 i : ℤ) = adj 175 i + 1048576 ∧
  (cut C5 i : ℤ) = adj 176 i + 1048576 ∧
  (cut C6 i : ℤ) = adj 177 i + 1048576 ∧
  (cut C7 i : ℤ) = adj 178 i + 1048576

instance (i : ℕ) : Decidable (laneValues i) := by unfold laneValues; infer_instance

set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
lemma laneExact : ∀ i : Fin 179, laneValues i.val := by decide +kernel

end XFour.Projection

namespace XFour.Projection
noncomputable def score (w i : ℕ) : ℝ := (cut (col w) i : ℝ) - mid w

def rawScore (w i : ℕ) : ℤ :=
  ((dig w 0 : ℤ) - 281474976710656) * adj 171 i +
  ((dig w 1 : ℤ) - 281474976710656) * adj 172 i +
  ((dig w 2 : ℤ) - 281474976710656) * adj 173 i +
  ((dig w 3 : ℤ) - 281474976710656) * adj 174 i +
  ((dig w 4 : ℤ) - 281474976710656) * adj 175 i +
  ((dig w 5 : ℤ) - 281474976710656) * adj 176 i +
  ((dig w 6 : ℤ) - 281474976710656) * adj 177 i +
  ((dig w 7 : ℤ) - 281474976710656) * adj 178 i

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
lemma score_eq (w i : ℕ) (hi : i ∈ I) : score w i = (rawScore w i : ℝ) := by
  have hil : i < 179 := Finset.mem_range.mp hi
  have he : laneValues i := laneExact ⟨i,hil⟩
  obtain ⟨ho,h0,h1,h2,h3,h4,h5,h6,h7⟩ := he
  have hiZ : (cut (col w) i : ℤ) - mid w = rawScore w i := by
    rw [col_cut w i hil]
    simp only [eva, mid, Nat.cast_add, Nat.cast_mul, ho,h0,h1,h2,h3,h4,h5,h6,h7]
    unfold rawScore
    push_cast
    ring
  unfold score
  rw [← hiZ, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
lemma scoreRel (w i j k x y : ℕ) (hi : i ∈ I) (hj : j ∈ I) (hk : k ∈ I)
    (hx : x ∈ I) (hy : y ∈ I) (a b c d e : ℝ)
    (h : ∀ t : Fin 8, a * (adj (171 + t.val) i : ℝ) + b * (adj (171 + t.val) j : ℝ) +
      c * (adj (171 + t.val) k : ℝ) + d * (adj (171 + t.val) x : ℝ) +
      e * (adj (171 + t.val) y : ℝ) = 0) :
    a * score w i + b * score w j + c * score w k + d * score w x + e * score w y = 0 := by
  rw [score_eq w i hi, score_eq w j hj, score_eq w k hk, score_eq w x hx, score_eq w y hy]
  unfold rawScore
  push_cast
  linear_combination
    ((dig w 0 : ℝ) - 281474976710656) * h ⟨0,by decide⟩ +
    ((dig w 1 : ℝ) - 281474976710656) * h ⟨1,by decide⟩ +
    ((dig w 2 : ℝ) - 281474976710656) * h ⟨2,by decide⟩ +
    ((dig w 3 : ℝ) - 281474976710656) * h ⟨3,by decide⟩ +
    ((dig w 4 : ℝ) - 281474976710656) * h ⟨4,by decide⟩ +
    ((dig w 5 : ℝ) - 281474976710656) * h ⟨5,by decide⟩ +
    ((dig w 6 : ℝ) - 281474976710656) * h ⟨6,by decide⟩ +
    ((dig w 7 : ℝ) - 281474976710656) * h ⟨7,by decide⟩
end XFour.Projection

namespace XFour.Projection

def IsSafe (x y : ℕ) : Prop := full.testBit x = true ∧ full.testBit y = true ∧
  (friends x).testBit y = true ∧ (friends y).testBit x = true ∧ x ≠ y
instance (x y : ℕ) : Decidable (IsSafe x y) := by unfold IsSafe; infer_instance

set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
lemma safe_mem : ∀ x y : Fin 179, goodPair x.val y.val → IsSafe x.val y.val := by
  decide +kernel

private lemma bitstep (c i x : ℕ) : (c ||| (1 <<< i)).testBit x = true ↔
    c.testBit x = true ∨ i = x := by
  rw [Nat.testBit_or, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, Bool.or_eq_true,
    decide_eq_true_eq]

def seen (T : Finset ℕ) (c x : ℕ) : Prop := c.testBit x = true ∧ x ∉ T
private lemma seen_step {T : Finset ℕ} {c i x : ℕ} (h : seen T (c ||| (1 <<< i)) x) :
    seen T c x ∨ i = x :=
  ((bitstep c i x).mp h.1).imp_left (fun e => ⟨e,h.2⟩)

noncomputable def ratio (r d : ℕ) : ℝ := (r : ℝ) / d

def bot (p u i : ℕ) : ℕ := den (cut p i) u
noncomputable def key (p q u v i : ℕ) : ℝ :=
  ratio (num (cut p i) (cut q i) u v (bot p u i)) (bot p u i)

variable {T : Finset ℕ} {c i x y f g p q u v : ℕ} {L : ℝ}

def Bound (p q u v : ℕ) (T : Finset ℕ) (c f x y : ℕ) (L : ℝ) : Prop :=
  seen T c x → 0 < bot p u x ∧ key p q u v x ≤ L ∧
     (key p q u v x = L → f.testBit y = true)

structure Inv (p q u v : ℕ) (T : Finset ℕ) (c f x y : ℕ) (L : ℝ) : Prop where
  left : Bound p q u v T c f x y L
  right : Bound p q u v T c f y x L
  distinct : seen T c x → seen T c y → key p q u v x ≠ key p q u v y

private lemma nextBound (old : Bound p q u v T c f x y L)
    (fr : (friends x).testBit y = true) (hi : 0 < bot p u i)
    (cmp : L ≤ key p q u v i)
    (update : L = key p q u v i → f.testBit y = true → g.testBit y = true)
    (fresh : (friends i).testBit y = true → g.testBit y = true) :
    Bound p q u v T (c ||| (1 <<< i)) g x y (key p q u v i) := by
  intro h
  rcases seen_step h with sx|rfl
  · obtain ⟨hp,le,edge⟩ := old sx
    refine ⟨hp,le.trans cmp,fun e => ?_⟩
    have e' := le.antisymm (e.symm ▸ cmp)
    exact update (e'.symm.trans e) (edge e')
  · exact ⟨hi,le_rfl,fun _ => fresh fr⟩

private lemma nextInv (old : Inv p q u v T c f x y L) (hs : IsSafe x y)
    (hi : 0 < bot p u i) (cmp : L ≤ key p q u v i)
    (tie : L = key p q u v i → f.testBit i = false)
    (update : ∀ z, L = key p q u v i → f.testBit z = true → g.testBit z = true)
    (fresh : ∀ z, (friends i).testBit z = true → g.testBit z = true) :
    Inv p q u v T (c ||| (1 <<< i)) g x y (key p q u v i) := by
  refine ⟨nextBound old.left hs.2.2.1 hi cmp (update y) (fresh y),
    nextBound old.right hs.2.2.2.1 hi cmp (update x) (fresh x),?_⟩
  intro ax ay e
  rcases seen_step ax with sx|ix <;> rcases seen_step ay with sy|iy
  · exact old.distinct sx sy e
  · subst i
    obtain ⟨_,le,edge⟩ := old.left sx
    have e' := le.antisymm (e.symm ▸ cmp)
    exact Bool.noConfusion ((edge e').symm.trans (tie (e'.symm.trans e)))
  · subst i
    obtain ⟨_,le,edge⟩ := old.right sy
    have e' := le.antisymm (e ▸ cmp)
    exact Bool.noConfusion ((edge e').symm.trans (tie (e'.symm.trans e.symm)))
  · exact hs.2.2.2.2 (ix.symm.trans iy)


structure Separated (p q u v : ℕ) (T : Finset ℕ) (x y : ℕ) : Prop where
  left : x ∉ T → 0 < bot p u x
  right : y ∉ T → 0 < bot p u y
  distinct : x ∉ T → y ∉ T → key p q u v x ≠ key p q u v y

private lemma ratio_lt {a b r d : ℕ} (hb : 0 < b) (hd : 0 < d)
    (less : a*d < r*b) : ratio a b < ratio r d := by
  apply (div_lt_div_iff₀ (Nat.cast_pos.mpr hb) (Nat.cast_pos.mpr hd)).mpr
  exact_mod_cast less

private lemma ratio_eq {a b r d : ℕ} (hb : 0 < b) (hd : 0 < d)
    (eq : a*d = r*b) : ratio a b = ratio r d := by
  apply (div_eq_div_iff (Nat.cast_pos.mpr hb).ne' (Nat.cast_pos.mpr hd).ne').mpr
  exact_mod_cast eq

set_option maxHeartbeats 3000000 in
private lemma scanAux (hs : IsSafe x y) {n tape prev deno : ℕ}
    (hd : 0 < deno) (inv : Inv p q u v T c f x y (ratio prev deno))
    (h : scan p q u v n tape prev deno c f = true) : Separated p q u v T x y := by
  induction n generalizing tape prev deno c f with
  | zero =>
    rw [scan, beq_iff_eq] at h
    subst c
    exact ⟨fun hx => (inv.left ⟨hs.1,hx⟩).1, fun hy => (inv.right ⟨hs.2.1,hy⟩).1,
      fun hx hy => inv.distinct ⟨hs.1,hx⟩ ⟨hs.2.1,hy⟩⟩
  | succ n ih =>
    let i := tape % 256
    let d := bot p u i
    let r := num (cut p i) (cut q i) u v d
    rw [scan] at h
    change (if d == 0 then false
      else if prev * d < r * deno then
        scan p q u v n (tape >>> 8) r d (c ||| (1 <<< i)) (friends i)
      else if prev * d == r * deno && !f.testBit i then
        scan p q u v n (tape >>> 8) r d (c ||| (1 <<< i)) (f ||| friends i)
      else false) = true at h
    by_cases dz : d = 0
    · simp [dz] at h
    have dpos : 0 < d := Nat.pos_of_ne_zero dz
    rw [ite_eq_right (by simpa using dz : ¬(d == 0) = true)] at h
    split at h
    · rename_i less
      have lt : ratio prev deno < key p q u v i := ratio_lt hd dpos less
      exact ih dpos (nextInv inv hs dpos lt.le (fun e => (lt.ne e).elim)
        (fun _ e => (lt.ne e).elim) (fun _ fr => fr)) h
    · split at h
      · rename_i eq
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at eq
        have eq' : ratio prev deno = key p q u v i := ratio_eq hd dpos eq.1
        exact ih dpos (nextInv inv hs dpos eq'.le (fun _ => eq.2)
          (fun z _ hz => by rw [Nat.testBit_or, Bool.or_eq_true]; exact .inl hz)
          (fun z hz => by rw [Nat.testBit_or, Bool.or_eq_true]; exact .inr hz)) h
      · contradiction

def scoreTrip (a i j k : ℕ) : Prop :=
  cut (col a) i = mid a ∧ cut (col a) j = mid a ∧ cut (col a) k = mid a

lemma check_sep {j k n a b tape : ℕ} (hs : IsSafe x y) (h : check i j k a b tape n = true) :
    scoreTrip a i j k ∧ scoreTrip b i j k ∧
    Separated (col a) (col b) (mid a) (mid b) {i,j,k} x y := by
  simp only [check, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨ai,bi⟩,aj⟩,bj⟩,ak⟩,bk⟩,s⟩ := h
  refine ⟨⟨ai,aj,ak⟩,⟨bi,bj,bk⟩,scanAux hs (by decide : 0 < 1) ?_ s⟩
  have hn (z : ℕ) : ¬seen {i,j,k}
      (full &&& ((1 <<< i) ||| (1 <<< j) ||| (1 <<< k))) z := by
    rintro ⟨hc,hz⟩
    simp only [Nat.testBit_and, Nat.testBit_or, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow,
      Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hc
    apply hz
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases hc.2 with (h|h)|h <;> simp [h]
  exact ⟨fun h => (hn x h).elim,fun h => (hn y h).elim,fun h => (hn x h).elim⟩

end XFour.Projection

namespace XFour.Projection

private lemma mid_lt (w : ℕ) : mid w < radix := by
  have t (i : ℕ) : dig w i < 562949953421312 := Nat.mod_lt _ (by decide)
  have t0 := t 0
  have t1 := t 1
  have t2 := t 2
  have t3 := t 3
  have t4 := t 4
  have t5 := t 5
  have t6 := t 6
  have t7 := t 7
  unfold mid radix
  omega

private lemma cut_lt (p i : ℕ) : cut p i < radix :=
  Nat.mod_lt _ (by decide)

private lemma frac_ok {a b u v : ℕ} (hb : b < radix) (hv : v < radix)
    (hd : 0 < den a u) :
    (a : ℝ) - u ≠ 0 ∧
    ratio (num a b u v (den a u)) (den a u) =
      (radix : ℝ) + ((b : ℝ) - v) / ((a : ℝ) - u) := by
  unfold den at hd
  by_cases ha : a > u
  · have hd' : den a u = a-u := by unfold den; omega
    have hn : (a : ℝ) - u ≠ 0 := (sub_pos.mpr (Nat.cast_lt.mpr ha)).ne'
    have hsub : v ≤ b + (a-u) * radix := by
      have z := Nat.mul_le_mul_right radix (show 1 ≤ a-u by omega)
      omega
    refine ⟨hn,?_⟩
    unfold ratio num
    rw [hd', ite_eq_left ha, show (75557863725914323419136:ℕ) = radix from rfl, Nat.cast_sub (show v ≤ b+(a-u)*radix from hsub)]
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub ha.le]
    field_simp
    ring
  · have small : a < u := by omega
    have hd' : den a u = u-a := by unfold den; omega
    have hn : (a : ℝ) - u ≠ 0 := (sub_neg.mpr (Nat.cast_lt.mpr small)).ne
    have hsub : b ≤ v + (u-a) * radix := by
      have z := Nat.mul_le_mul_right radix (show 1 ≤ u-a by omega)
      omega
    refine ⟨hn,?_⟩
    unfold ratio num
    rw [hd', ite_eq_right ha, show (75557863725914323419136:ℕ) = radix from rfl, Nat.cast_sub (show b ≤ v+(u-a)*radix from hsub)]
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub small.le]
    have hn' : (u : ℝ) - a ≠ 0 := (sub_pos.mpr (Nat.cast_lt.mpr small)).ne'
    field_simp
    ring

private lemma slope_ok {u v x : ℕ} (h : 0 < bot (col u) (mid u) x) :
    score u x ≠ 0 ∧ key (col u) (col v) (mid u) (mid v) x =
      (radix : ℝ) + score v x / score u x :=
  frac_ok (cut_lt (col v) x) (mid_lt v) h

private lemma onTrip {w i j k x : ℕ} (h : scoreTrip w i j k)
    (hx : x ∈ ({i,j,k} : Finset ℕ)) : score w x = 0 := by
  obtain ⟨hi,hj,hk⟩ := h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl|rfl|rfl <;> simp [score,hi,hj,hk]

lemma safe_core (i j k x y : ℕ) (hi : i ∈ I) (hj : j ∈ I) (hk : k ∈ I)
    (hx : x ∈ I) (hy : y ∈ I) (hs : goodPair x y)
    {u v tape n : ℕ} (hc : check i j k u v tape n = true)
    (a b c d e : ℝ)
    (h : ∀ t : Fin 8, a * (adj (171 + t.val) i : ℝ) + b * (adj (171 + t.val) j : ℝ) +
      c * (adj (171 + t.val) k : ℝ) + d * (adj (171 + t.val) x : ℝ) +
      e * (adj (171 + t.val) y : ℝ) = 0) :
    (x ∉ ({i,j,k}:Finset ℕ) → d = 0) ∧ (y ∉ ({i,j,k}:Finset ℕ) → e = 0) := by
  have good : IsSafe x y := safe_mem ⟨x,Finset.mem_range.mp hx⟩ ⟨y,Finset.mem_range.mp hy⟩ hs
  obtain ⟨tu,tv,sep⟩ := check_sep good hc
  have red (w : ℕ) (tw : scoreTrip w i j k) :
      d * score w x + e * score w y = 0 := by
    have eq := scoreRel w i j k x y hi hj hk hx hy a b c d e h
    rw [onTrip tw (show i ∈ ({i,j,k} : Finset ℕ) by simp),
      onTrip tw (show j ∈ ({i,j,k} : Finset ℕ) by simp),
      onTrip tw (show k ∈ ({i,j,k} : Finset ℕ) by simp)] at eq
    simpa only [mul_zero,zero_add] using eq
  have eu := red u tu
  have ev := red v tv
  by_cases dx : x ∈ ({i,j,k}:Finset ℕ)
  · refine ⟨fun hn => (hn dx).elim, fun dy => ?_⟩
    rw [onTrip tu dx,mul_zero,zero_add] at eu
    exact (mul_eq_zero.mp eu).resolve_right (slope_ok (v:=v) (sep.right dy)).1
  by_cases dy : y ∈ ({i,j,k}:Finset ℕ)
  · refine ⟨fun _ => ?_,fun hn => (hn dy).elim⟩
    rw [onTrip tu dy,mul_zero,add_zero] at eu
    exact (mul_eq_zero.mp eu).resolve_right (slope_ok (v:=v) (sep.left dx)).1
  obtain ⟨nx,sx⟩ := slope_ok (v:=v) (sep.left dx)
  obtain ⟨ny,sy⟩ := slope_ok (v:=v) (sep.right dy)
  have neq : score v x * score u y - score v y * score u x ≠ 0 := by
    intro he
    apply sep.distinct dx dy
    rw [sx,sy,(div_eq_div_iff nx ny).mpr (sub_eq_zero.mp he)]
  constructor
  · intro _
    apply (mul_eq_zero.mp (show _ * d = 0 from ?_)).resolve_left neq
    linear_combination score u y * ev - score v y * eu
  · intro _
    apply (mul_eq_zero.mp (show _ * e = 0 from ?_)).resolve_left neq
    linear_combination score v x * eu - score u x * ev

end XFour.Projection
