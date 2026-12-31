import Mathlib

namespace GQ
open scoped Classical

noncomputable def piece (P E : Finset ℕ) (j : ℤ) : Finset ℕ :=
  E.filter fun x => ∃ p ∈ P, (x : ℤ) = (p : ℤ) + j

noncomputable def block (P E : Finset ℕ) (s j : ℤ) : Finset ℕ :=
  piece P E j ∪ piece P E (s-j)

def good (P E : Finset ℕ) (s j : ℤ) : Prop :=
  j = s-j ∨ Disjoint (piece P E j) (piece P E (s-j))

def Closed (P E : Finset ℕ) (s : ℤ) (D : Finset ℤ) : Prop :=
  ∀ j ∈ D, s-j ∈ D ∧ ∀ p ∈ P, ∃ x ∈ E, (x:ℤ) = (p:ℤ)+j

def Decomp (P E : Finset ℕ) (s : ℤ) (D : Finset ℤ) (w : ℕ → ℝ) : Prop :=
  ∃ v : ℤ → ℝ, (∀ j ∈ D, 0 ≤ v j ∧ v j = v (s-j)) ∧
    ∀ x ∈ E, w x = ∑ j ∈ D, if x ∈ piece P E j then v j else 0

def Legal (E J : Finset ℕ) (M : ℕ → ℕ → ℝ) (W : Finset ℕ) : Prop :=
  W ⊆ E ∧ ∀ d ∈ J, ∑ x ∈ W, M d x = 0

noncomputable def fam (E J : Finset ℕ) (M : ℕ → ℕ → ℝ) : Finset (Finset ℕ) :=
  E.powerset.filter fun W => W.Nonempty ∧ Legal E J M W

def Valid (E J : Finset ℕ) (M : ℕ → ℕ → ℝ) (w : ℕ → ℝ) : Prop :=
  (∀ x ∈ E, 0 ≤ w x ∧ w x ≤ 1) ∧ (∀ d ∈ J, ∑ x ∈ E, M d x * w x = 0)

def Pack (E : Finset ℕ) (F : Finset (Finset ℕ)) (z : Finset ℕ → ℝ) : Prop :=
  (∀ W ∈ F, 0 ≤ z W) ∧ (∀ x ∈ E, (∑ W ∈ F, if x ∈ W then z W else 0) ≤ 1)

noncomputable def score (B : Finset ℕ) (F : Finset (Finset ℕ)) (z : Finset ℕ → ℝ) :=
  ∑ W ∈ F, z W * ((W ∩ B).card : ℝ)

noncomputable def mask (W : Finset ℕ) (x : ℕ) : ℝ := if x ∈ W then 1 else 0

variable {P E J : Finset ℕ} {s : ℤ} {D : Finset ℤ} {M : ℕ → ℕ → ℝ}

theorem mem_fam {W : Finset ℕ} : W ∈ fam E J M ↔ W.Nonempty ∧ Legal E J M W := by
  rw [fam, Finset.mem_filter, Finset.mem_powerset]
  exact ⟨fun h => h.2, fun h => ⟨h.2.1, h⟩⟩

theorem piece_sub (P E : Finset ℕ) (j : ℤ) : piece P E j ⊆ E :=
  Finset.filter_subset _ _

theorem block_sub (P E : Finset ℕ) (s j : ℤ) : block P E s j ⊆ E :=
  Finset.union_subset (piece_sub P E j) (piece_sub P E (s-j))

theorem block_reflect (P E : Finset ℕ) (s j : ℤ) :
    block P E s (s-j) = block P E s j := by
  rw [block, block, sub_sub_cancel, Finset.union_comm]

theorem block_ne (hP : P.Nonempty) (hd : Closed P E s D) {j : ℤ} (hj : j ∈ D) :
    (block P E s j).Nonempty := by
  obtain ⟨p, hp⟩ := hP
  obtain ⟨x, hx, eq⟩ := (hd j hj).2 p hp
  exact ⟨x, Finset.mem_union.mpr (.inl (Finset.mem_filter.mpr ⟨hx, p, hp, eq⟩))⟩

theorem valid_mask {W : Finset ℕ} (hW : Legal E J M W) : Valid E J M (mask W) := by
  constructor
  · intro x _
    by_cases hx : x ∈ W <;> simp [mask, hx]
  · intro d hd
    have eq : E.filter (fun x => x ∈ W) = W := by
      ext x
      exact Finset.mem_filter.trans ⟨fun h => h.2, fun h => ⟨hW.1 h, h⟩⟩
    simp only [mask, mul_ite, mul_one, mul_zero, ← Finset.sum_filter, eq, hW.2 d hd]

end GQ

namespace GQ
open scoped Classical
variable {P E J : Finset ℕ} {s : ℤ} {D : Finset ℤ} {M : ℕ → ℕ → ℝ}
    {W : Finset ℕ} {v : ℤ → ℝ}

private theorem pairBound
    (hv : ∀ j ∈ D, 0 ≤ v j ∧ v j = v (s-j))
    (hs : ∀ x ∈ E, mask W x = ∑ j ∈ D, if x ∈ piece P E j then v j else 0)
    {x : ℕ} {j k : ℤ} (hj : j ∈ D) (hk : k ∈ D) (hne : j ≠ k)
    (hxj : x ∈ piece P E j) (hxk : x ∈ piece P E k) : v j + v k ≤ 1 := by
  let f := fun i => if x ∈ piece P E i then v i else 0
  have hb : ({j,k} : Finset ℤ) ⊆ D := by rw [Finset.insert_subset_iff, Finset.singleton_subset_iff]; exact ⟨hj,hk⟩
  calc
    _ = ∑ i ∈ ({j,k} : Finset ℤ), f i := by simp [f,hne,hxj,hxk]
    _ ≤ ∑ i ∈ D, f i := Finset.sum_le_sum_of_subset_of_nonneg hb (by
      intro i hi _
      exact ite_nonneg (hv i hi).1 le_rfl)
    _ = mask W x := (hs x (piece_sub _ _ _ hxj)).symm
    _ ≤ 1 := by unfold mask; split <;> norm_num

theorem binary (hP : P.Nonempty) (hd : Closed P E s D)
    (hv : ∀ j ∈ D, 0 ≤ v j ∧ v j = v (s-j))
    (hs : ∀ x ∈ E, mask W x = ∑ j ∈ D, if x ∈ piece P E j then v j else 0) :
    ∀ j ∈ D, v j = 0 ∨ v j = 1 := by
  intro l hl
  by_contra bad
  let A := D.filter (fun j => ¬ (v j = 0 ∨ v j = 1))
  have hA : A.Nonempty := ⟨l, Finset.mem_filter.mpr ⟨hl, bad⟩⟩
  let j := A.min' hA
  have hjA : j ∈ A := A.min'_mem hA
  obtain ⟨hj, hjb⟩ := Finset.mem_filter.mp hjA
  have hp : 0 < v j := lt_of_le_of_ne (hv j hj).1 (fun h => hjb (.inl h.symm))
  let p := P.min' hP
  obtain ⟨x, hx, ex⟩ := (hd j hj).2 p (P.min'_mem hP)
  have hxj : x ∈ piece P E j := Finset.mem_filter.mpr ⟨hx, p, P.min'_mem hP, ex⟩
  have hh := hs x hx
  rw [Finset.sum_eq_single_of_mem j hj, ite_eq_left hxj] at hh
  · apply hjb
    rw [← hh, mask]
    split <;> simp
  · intro i hi hne
    by_cases hxi : x ∈ piece P E i
    · rw [ite_eq_left hxi]
      obtain ⟨q, hq, eq⟩ := (Finset.mem_filter.mp hxi).2
      have hle : p ≤ q := P.min'_le q hq
      have hlt : i < j := by omega
      have h01 : v i = 0 ∨ v i = 1 := by
        by_contra hh'
        exact hlt.not_ge (A.min'_le i (Finset.mem_filter.mpr ⟨hi, hh'⟩))
      rcases h01 with h0 | h1
      · exact h0
      · have := pairBound hv hs hi hj hne hxi hxj
        linarith
    · exact ite_eq_right hxi

theorem cover (hP : P.Nonempty) (hd : Closed P E s D)
    (hr : ∀ w, Valid E J M w → Decomp P E s D w) (hW : Legal E J M W)
    {x : ℕ} (hx : x ∈ W) :
    ∃ j ∈ D, good P E s j ∧ x ∈ block P E s j ∧ block P E s j ⊆ W := by
  obtain ⟨v, hv, hs⟩ := hr _ (valid_mask hW)
  have hb := binary hP hd hv hs
  have ex : ∃ j ∈ D, x ∈ piece P E j ∧ v j = 1 := by
    by_contra! he
    have eq := hs x (hW.1 hx)
    rw [Finset.sum_eq_zero] at eq
    · simp [mask,hx] at eq
    · intro j hj
      by_cases h : x ∈ piece P E j
      · rw [ite_eq_left h]
        exact (hb j hj).resolve_right (he j hj h)
      · exact ite_eq_right h
  obtain ⟨j,hj,hxj,hj1⟩ := ex
  have hk := (hd j hj).1
  have hk1 := (hv j hj).2.symm.trans hj1
  have sub (i : ℤ) (hi : i ∈ D) (hi1 : v i = 1) : piece P E i ⊆ W := by
    intro y hy
    have hle : 1 ≤ mask W y := by
      rw [hs y (piece_sub _ _ _ hy)]
      have h' := Finset.single_le_sum (s := D)
        (f := fun l => if y ∈ piece P E l then v l else 0)
        (fun l hl => ite_nonneg (hv l hl).1 le_rfl) hi
      rw [ite_eq_left hy, hi1] at h'
      exact h'
    by_contra hn
    simp [mask,hn] at hle
    linarith
  refine ⟨j,hj,?_,Finset.mem_union.mpr (.inl hxj),
    Finset.union_subset (sub j hj hj1) (sub _ hk hk1)⟩
  by_cases he : j = s-j
  · exact .inl he
  right
  refine Finset.disjoint_left.mpr ?_
  intro y hy hy'
  have := pairBound hv hs hj hk he hy hy'
  linarith

end GQ

namespace GQ
open scoped Classical
variable {P Q E J : Finset ℕ} {s : ℤ} {D : Finset ℤ}

noncomputable def cnt (P : Finset ℕ) (d x : ℕ) : ℝ :=
  ((P.filter fun p => Nat.dist p x = d).card : ℝ)

noncomputable def diff (P Q : Finset ℕ) (d x : ℕ) := cnt P d x - cnt Q d x

def Shift (P T : Finset ℕ) (j : ℤ) : Prop :=
  (∀ p ∈ P, 0 ≤ (p:ℤ)+j) ∧
  (∀ x, x ∈ T ↔ ∃ p ∈ P, (x:ℤ) = (p:ℤ)+j)

private theorem sum_shift {T : Finset ℕ} {j : ℤ} (ht : Shift P T j) (f : ℕ → ℝ) :
    ∑ x ∈ T, f x = ∑ p ∈ P, f ((p:ℤ)+j).toNat := by
  symm
  refine Finset.sum_bij (fun p _ => ((p:ℤ)+j).toNat) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro p hp
    exact (ht.2 _).mpr ⟨p,hp,Int.toNat_of_nonneg (ht.1 p hp)⟩
  · intro a ha b hb he
    have ha' := ht.1 a ha
    have hb' := ht.1 b hb
    omega
  · intro x hx
    obtain ⟨p,hp,eq⟩ := (ht.2 _).mp hx
    exact ⟨p,hp,by omega⟩

private theorem shift_piece (hd : Closed P E s D) {j : ℤ} (hj : j ∈ D) :
    Shift P (piece P E j) j := by
  constructor
  · intro p hp
    obtain ⟨x,_,eq⟩ := (hd j hj).2 p hp
    omega
  · intro x
    constructor
    · exact fun h => (Finset.mem_filter.mp h).2
    · rintro ⟨p,hp,he⟩
      obtain ⟨y,hy,eq⟩ := (hd j hj).2 p hp
      have : x = y := by omega
      exact Finset.mem_filter.mpr ⟨this.symm ▸ hy,p,hp,he⟩

private theorem cnt_eq (P : Finset ℕ) (d x : ℕ) :
    cnt P d x = ∑ p ∈ P, if Nat.dist p x = d then (1:ℝ) else 0 := by
  simp [cnt]

theorem legal_block (ht : Shift P Q s) (hd : Closed P E s D) {j : ℤ}
    (hj : j ∈ D) (hg : good P E s j) : Legal E J (diff P Q) (block P E s j) := by
  refine ⟨block_sub _ _ _ _, ?_⟩
  intro d _
  have flip (i : ℤ) (hi : i ∈ D) :
      (∑ x ∈ piece P E i, cnt P d x) = ∑ x ∈ piece P E (s-i), cnt Q d x := by
    have ha := shift_piece hd hi
    have hb := shift_piece hd (hd i hi).1
    rw [sum_shift ha, sum_shift hb]
    simp_rw [cnt_eq]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b bP
    rw [sum_shift ht]
    apply Finset.sum_congr rfl
    intro a aP
    have ea := ha.1 a aP
    have eb := hb.1 b bP
    have ec := ht.1 a aP
    have eq : Nat.dist b ((a:ℤ)+i).toNat =
        Nat.dist ((a:ℤ)+s).toNat ((b:ℤ)+(s-i)).toNat := by
      unfold Nat.dist
      omega
    rw [eq]
  have fj := flip j hj
  rcases hg with hs | hdis
  · rw [← hs] at fj
    rw [block, ← hs, Finset.union_idempotent]
    simp only [diff, Finset.sum_sub_distrib, fj, sub_self]
  · have fk := flip (s-j) (hd j hj).1
    rw [sub_sub_cancel] at fk
    rw [block, Finset.sum_union hdis]
    simp only [diff, Finset.sum_sub_distrib]
    linarith

end GQ

namespace GQ
open scoped Classical

variable {P E J B : Finset ℕ} {s : ℤ} {D : Finset ℤ} {M : ℕ → ℕ → ℝ}
    {F : Finset (Finset ℕ)} {z : Finset ℕ → ℝ} {i t : ℝ}

theorem score_eq {U : Finset ℕ} (h : ∀ W ∈ F, W ⊆ U) (B : Finset ℕ)
    (z : Finset ℕ → ℝ) : score B F z =
      ∑ x ∈ U ∩ B, ∑ W ∈ F, if x ∈ W then z W else 0 := by
  unfold score
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro W hw
  have eq : (U ∩ B).filter (fun x => x ∈ W) = W ∩ B := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_inter]
    exact ⟨fun a => ⟨a.2, a.1.2⟩, fun a => ⟨⟨h W hw a.1, a.2⟩, a.1⟩⟩
  rw [← Finset.sum_filter, eq, Finset.sum_const, nsmul_eq_mul, mul_comm]

theorem outside (hp : Pack E F z) (ht : score B F z = t) (hlt : i < t)
    {U : Finset ℕ} (hU : U ⊆ E) (hi : ((U ∩ B).card : ℝ) ≤ i) :
    ∃ W ∈ F, ∃ x ∈ W, x ∉ U := by
  by_contra! h
  have hs : ∀ W ∈ F, W ⊆ U := fun W hw _ hx => h W hw _ hx
  have : t ≤ i := calc
    t = ∑ x ∈ U ∩ B, ∑ W ∈ F, if x ∈ W then z W else 0 :=
      ht.symm.trans (score_eq hs B z)
    _ ≤ ∑ _x ∈ U ∩ B, (1:ℝ) := Finset.sum_le_sum (fun x hx =>
      hp.2 x (hU (Finset.mem_inter.mp hx).1))
    _ = ((U ∩ B).card : ℝ) := by simp
    _ ≤ i := hi
  exact hlt.not_ge this

theorem evade (hp : Pack E F z) (ht : score B F z = t) (hlt : i < t)
    (hi : 0 ≤ i) (hb : ∀ W ∈ F, ((W ∩ B).card : ℝ) ≤ i)
    {x : ℕ} (hx : x ∈ E) : ∃ W ∈ F, x ∉ W := by
  by_contra! h
  have hcap : ∑ W ∈ F, z W ≤ 1 := by
    calc
      _ = ∑ W ∈ F, if x ∈ W then z W else 0 :=
        Finset.sum_congr rfl (fun W hw => (ite_eq_left (h W hw)).symm)
      _ ≤ 1 := hp.2 x hx
  apply hlt.not_ge
  calc
    t = ∑ W ∈ F, z W * ((W ∩ B).card : ℝ) := ht.symm
    _ ≤ ∑ W ∈ F, z W * i := Finset.sum_le_sum (fun W hw =>
      mul_le_mul_of_nonneg_left (hb W hw) (hp.1 W hw))
    _ = (∑ W ∈ F, z W) * i := (Finset.sum_mul _ _ _).symm
    _ ≤ i := mul_le_of_le_one_left hi hcap

theorem packBlocks (hd : Closed P E s D) (hg : ∀ j ∈ D, good P E s j)
    (hf : ∀ j ∈ D, block P E s j ∈ F)
    (hF : ∀ W ∈ F, W ⊆ E) (B : Finset ℕ)
    {w : ℕ → ℝ} (hw : Valid E J M w) (hr : Decomp P E s D w) :
    ∃ z, Pack E F z ∧ score B F z = ∑ x ∈ E ∩ B, w x := by
  obtain ⟨v,hv,hs⟩ := hr
  let O := block P E s
  let α := fun j => if j = s-j then v j else v j / 2
  let z := fun W => ∑ j ∈ D.filter (fun j => O j = W), α j
  have heq (x : ℕ) (hx : x ∈ E) :
      (∑ W ∈ F, if x ∈ W then z W else 0) = w x := by
    let u := fun j => if x ∈ piece P E j then v j else 0
    let b := fun j => if x ∈ O j then α j else 0
    have pair (j : ℤ) (hj : j ∈ D) : 2 * b j = u j + u (s-j) := by
      have eq := (hv j hj).2
      by_cases hfix : j = s-j
      · simp only [b,u,O,block,Finset.mem_union,α,← hfix, or_self, ite_true]
        ring
      · have hn := hfix
        have hdis := (hg j hj).resolve_left hfix
        by_cases ha : x ∈ piece P E j
        · have hb := Finset.disjoint_left.mp hdis ha
          simp [b,u,O,block,α,hn,ha,hb]
          ring
        · by_cases hb : x ∈ piece P E (s-j)
          · simp [b,u,O,block,α,hn,ha,hb,eq]
            ring
          · simp [b,u,O,block,α,ha,hb]
    have shiftSum : (∑ j ∈ D, u (s-j)) = ∑ j ∈ D, u j := by
      refine Finset.sum_bij (fun j _ => s-j) (fun j hj => (hd j hj).1)
        (fun i _ j _ e => by omega) ?_ (fun _ _ => rfl)
      exact fun j hj => ⟨s-j,(hd j hj).1,sub_sub_cancel _ _⟩
    have hb : (∑ j ∈ D, b j) = w x := by
      have htwo : 2 * (∑ j ∈ D, b j) = (∑ j ∈ D, u j) + ∑ j ∈ D, u j := by
        rw [Finset.mul_sum, Finset.sum_congr rfl pair, Finset.sum_add_distrib, shiftSum]
      have hw' : w x = ∑ j ∈ D, u j := hs x hx
      linarith
    rw [← hb, ← Finset.sum_fiberwise_of_maps_to (g := O) (t := F) hf b]
    apply Finset.sum_congr rfl
    intro W _
    by_cases h : x ∈ W
    · rw [ite_eq_left h]
      apply Finset.sum_congr rfl
      intro j hj
      have e := (Finset.mem_filter.mp hj).2
      simp only [b,e,ite_eq_left h]
    · rw [ite_eq_right h]
      symm
      apply Finset.sum_eq_zero
      intro j hj
      have e := (Finset.mem_filter.mp hj).2
      simp only [b,e,ite_eq_right h]
  refine ⟨z, ⟨?_, ?_⟩, ?_⟩
  · intro W _
    apply Finset.sum_nonneg
    intro j hj
    have h0 := (hv j (Finset.mem_filter.mp hj).1).1
    exact ite_nonneg h0 (by positivity)
  · intro x hx
    rw [heq x hx]
    exact (hw.1 x hx).2
  · rw [score_eq hF B z]
    exact Finset.sum_congr rfl (fun x hx => heq x (Finset.mem_inter.mp hx).1)

end GQ

namespace GQ
open scoped Classical

theorem three {P E J B : Finset ℕ} {s : ℤ} {D : Finset ℤ} {M : ℕ → ℕ → ℝ}
    (hP : P.Nonempty) (hd : Closed P E s D)
    (hr : ∀ w, Valid E J M w → Decomp P E s D w)
    (hok : ∀ j ∈ D, good P E s j → Legal E J M (block P E s j))
    {z : Finset ℕ → ℝ} {t i : ℝ} (hp : Pack E (fam E J M) z)
    (ht : score B (fam E J M) z = t) (hlt : i < t)
    (hi : ∀ W, Legal E J M W → ((W ∩ B).card : ℝ) ≤ i) :
    ∃ a ∈ D, ∃ b ∈ D, ∃ c ∈ D, good P E s a ∧ good P E s b ∧ good P E s c ∧
      block P E s a ≠ block P E s b ∧ block P E s a ≠ block P E s c ∧
      block P E s b ≠ block P E s c := by
  have emptyLegal : Legal E J M ∅ := ⟨Finset.empty_subset _, fun _ _ => Finset.sum_empty⟩
  have hnon : 0 ≤ i := by simpa using hi ∅ emptyLegal
  have avoid (x : ℕ) (hx : x ∈ E) :
      ∃ j ∈ D, good P E s j ∧ x ∉ block P E s j := by
    obtain ⟨W,hW,ha⟩ := evade hp ht hlt hnon
      (fun W hW => hi W (mem_fam.mp hW).2) hx
    obtain ⟨⟨y,hy⟩,hw⟩ := mem_fam.mp hW
    obtain ⟨j,hj,hg,_,hs⟩ := cover hP hd hr hw hy
    exact ⟨j,hj,hg,fun h => ha (hs h)⟩
  have beyond (U : Finset ℕ) (hU : Legal E J M U) :
      ∃ j ∈ D, good P E s j ∧ ∃ x ∈ block P E s j, x ∉ U := by
    obtain ⟨W,hW,x,hx,hout⟩ := outside hp ht hlt hU.1 (hi U hU)
    obtain ⟨j,hj,hg,hy,_⟩ := cover hP hd hr (mem_fam.mp hW).2 hx
    exact ⟨j,hj,hg,x,hy,hout⟩
  obtain ⟨a,ha,ga,x,hxa,_⟩ := beyond ∅ emptyLegal
  obtain ⟨b,hb,gb,hxb⟩ := avoid x (block_sub _ _ _ _ hxa)
  have hab : block P E s a ≠ block P E s b := fun eq => hxb (eq ▸ hxa)
  refine ⟨a,ha,b,hb,?_⟩
  by_cases hdis : Disjoint (block P E s a) (block P E s b)
  · have hu : Legal E J M (block P E s a ∪ block P E s b) := by
      refine ⟨Finset.union_subset (block_sub _ _ _ _) (block_sub _ _ _ _), ?_⟩
      intro d hd'
      rw [Finset.sum_union hdis, (hok a ha ga).2 d hd', (hok b hb gb).2 d hd', add_zero]
    obtain ⟨c,hc,gc,y,hy,hn⟩ := beyond _ hu
    refine ⟨c,hc,ga,gb,gc,hab,?_,?_⟩
    · intro eq
      exact hn (Finset.mem_union.mpr (.inl (eq.symm ▸ hy)))
    · intro eq
      exact hn (Finset.mem_union.mpr (.inr (eq.symm ▸ hy)))
  · obtain ⟨y,hya,hyb⟩ := Finset.not_disjoint_iff.mp hdis
    obtain ⟨c,hc,gc,hyc⟩ := avoid y (block_sub _ _ _ _ hya)
    exact ⟨c,hc,ga,gb,gc,hab,fun eq => hyc (eq ▸ hya),fun eq => hyc (eq ▸ hyb)⟩

end GQ

namespace GQ

theorem counting {P E : Finset ℕ} {s : ℤ} {D : Finset ℤ} (hd : Closed P E s D)
    {a b c u : ℤ} (ha : a ∈ D) (hb : b ∈ D) (hc : c ∈ D) (hu : u ∈ D)
    (ga : good P E s a) (gb : good P E s b) (gc : good P E s c)
    (gu : ¬ good P E s u) (hab : block P E s a ≠ block P E s b)
    (hac : block P E s a ≠ block P E s c) (hbc : block P E s b ≠ block P E s c) :
    7 ≤ D.card ∧ (D.card = 7 → ∃ j ∈ D, j+j=s) := by
  let o (j : ℤ) : Finset ℤ := {j,s-j}
  have sub (j : ℤ) (hj : j ∈ D) : o j ⊆ D :=
    Finset.insert_subset_iff.mpr ⟨hj, Finset.singleton_subset_iff.mpr (hd j hj).1⟩
  have dis (j k : ℤ) (h : j ≠ k) (e : j ≠ s-k) : Disjoint (o j) (o k) := by
    rw [Finset.disjoint_left]
    simp only [o, Finset.mem_insert, Finset.mem_singleton]
    omega
  have dif {j k : ℤ} (h : block P E s j ≠ block P E s k) :
      j ≠ k ∧ Disjoint (o j) (o k) := by
    have hn : j ≠ k := fun eq => h (by rw [eq])
    exact ⟨hn, dis j k hn (fun eq => h (by rw [eq, block_reflect]))⟩
  have bad {j : ℤ} (gj : good P E s j) : Disjoint (o j) (o u) := by
    apply dis j u
    · exact fun eq => gu (eq ▸ gj)
    · intro eq
      rw [eq, good, sub_sub_cancel] at gj
      exact gu (gj.imp Eq.symm (fun h => h.symm))
  have h := Finset.card_le_card (Finset.union_subset
    (Finset.union_subset (Finset.union_subset (sub a ha) (sub b hb)) (sub c hc)) (sub u hu))
  have size (j : ℤ) : (o j).card = if j+j=s then 1 else 2 := by
    by_cases e : j+j=s
    · rw [ite_eq_left e]
      simp [o, show s-j=j by omega]
    · rw [ite_eq_right e]
      simp [o, show j ≠ s-j by omega]
  obtain ⟨nab,dab⟩ := dif hab
  obtain ⟨nac,dac⟩ := dif hac
  obtain ⟨nbc,dbc⟩ := dif hbc
  have nu : u+u ≠ s := fun he => gu (.inl (by omega))
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_left.mpr ⟨bad ga,bad gb⟩,bad gc⟩),
    Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨dac,dbc⟩),
    Finset.card_union_of_disjoint dab, size, size, size, size, ite_eq_right nu] at h
  by_cases ea : a+a=s
  · exact ⟨by split_ifs at h <;> omega, fun _ => ⟨a,ha,ea⟩⟩
  by_cases eb : b+b=s
  · exact ⟨by split_ifs at h <;> omega, fun _ => ⟨b,hb,eb⟩⟩
  by_cases ec : c+c=s
  · exact ⟨by rw [ite_eq_right ea, ite_eq_right eb, ite_eq_left ec] at h; omega, fun _ => ⟨c,hc,ec⟩⟩
  rw [ite_eq_right ea, ite_eq_right eb, ite_eq_right ec] at h
  exact ⟨by omega, by omega⟩

end GQ

theorem Conjectures.TriangleLogSaving.Gq02 : (open scoped Classical in
∀ n : ℕ, ∀ P Q E : Finset ℕ, P ∪ Q ∪ E ⊆ Finset.Icc 0 n →
 Disjoint P Q → Disjoint (P ∪ Q) E → P.Nonempty → P.card = Q.card →
∀ s : ℤ, s ≠ 0 → (∀ z : ℤ, (∃ p ∈ P, z = (p:ℤ)+s) ↔ ∃ q ∈ Q, z = (q:ℤ)) →
∀ B : Finset ℕ,
∀ D : Finset ℤ, (∀ j ∈ D, s-j ∈ D ∧ ∀ p ∈ P, ∃ x ∈ E, (x:ℤ) = (p:ℤ)+j) →
let M := fun (d x : ℕ) =>
   ((P.filter fun p => Nat.dist p x = d).card:ℝ) -
   ((Q.filter fun q => Nat.dist q x = d).card:ℝ)
let J := Finset.Icc 1 n
let opt := fun (E : Finset ℕ) (f t i : ℝ) =>
  let valid := fun w : ℕ → ℝ =>
    (∀ x ∈ E, 0 ≤ w x ∧ w x ≤ 1) ∧ (∀ d ∈ J, ∑ x ∈ E, M d x * w x = 0)
  let legal := fun W : Finset ℕ => W ⊆ E ∧ ∀ d ∈ J, ∑ x ∈ W, M d x = 0
  let family := E.powerset.filter fun W => W.Nonempty ∧ legal W
  let pack := fun t : Finset ℕ → ℝ =>
    (∀ W ∈ family, 0 ≤ t W) ∧
    (∀ x ∈ E, (∑ W ∈ family, if x ∈ W then t W else 0) ≤ 1)
  let value := fun t : Finset ℕ → ℝ => ∑ W ∈ family, t W * ((W ∩ B).card:ℝ)
  let val := fun w : ℕ → ℝ => ∑ x ∈ E ∩ B, w x
  (∃ w, valid w ∧ val w = f) ∧ (∀ w, valid w → val w ≤ f) ∧
  (∃ z, pack z ∧ value z = t) ∧ (∀ z, pack z → value z ≤ t) ∧
  (∃ W, legal W ∧ ((W ∩ B).card:ℝ) = i) ∧ (∀ W, legal W → ((W ∩ B).card:ℝ) ≤ i)
let tr := fun (x : ℕ) (j : ℤ) => ∃ p ∈ P, (x:ℤ) = (p:ℤ)+j
let repr := fun (C : Finset ℤ) (v : ℤ → ℝ) (x : ℕ) =>
 ∑ j ∈ C, if tr x j then v j else 0
let valid := fun w : ℕ → ℝ =>
  (∀ x ∈ E, 0 ≤ w x ∧ w x ≤ 1) ∧ (∀ d ∈ J, ∑ x ∈ E, M d x * w x = 0)
(∀ w, valid w → ∃ v : ℤ → ℝ, (∀ j ∈ D, 0 ≤ v j ∧ v j = v (s-j)) ∧
  ∀ x ∈ E, w x = repr D v x) →
∀ f t i : ℝ, opt E f t i → i < t → t < f →
 7 ≤ D.card ∧ (D.card = 7 → ∃ j ∈ D, j+j=s)) := by
  classical
  intro n P Q E _ _ _ hP _ s _ hq B D hd M J opt tr repr valid hr f t i ho hit htf
  have hD : GQ.Closed P E s D := hd
  have hQ : GQ.Shift P Q s := by
    constructor
    · intro p hp
      obtain ⟨q,_,eq⟩ := (hq ((p:ℤ)+s)).mp ⟨p,hp,rfl⟩
      omega
    · intro x
      constructor
      · exact fun hx => (hq x).mpr ⟨x,hx,rfl⟩
      · intro hx
        obtain ⟨q,hq',eq⟩ := (hq x).mp hx
        have : x = q := by omega
        exact this.symm ▸ hq'
  have hrep : ∀ w, GQ.Valid E J M w → GQ.Decomp P E s D w := by
    intro w hw
    obtain ⟨v,hv,heq⟩ := hr w hw
    refine ⟨v,hv,?_⟩
    intro x hx
    rw [heq x hx]
    apply Finset.sum_congr rfl
    intro j _
    have e : x ∈ GQ.piece P E j ↔ tr x j :=
      Finset.mem_filter.trans (and_iff_right hx)
    simp only [e]
  have hok : ∀ j ∈ D, GQ.good P E s j → GQ.Legal E J M (GQ.block P E s j) :=
    fun _ hj hg => GQ.legal_block hQ hD hj hg
  obtain ⟨⟨w,hw,hwf⟩,_,⟨z,hz,hzt⟩,hmax,_,hbound⟩ := ho
  let legal := fun W : Finset ℕ => W ⊆ E ∧ ∀ d ∈ J, ∑ x ∈ W, M d x = 0
  let family := E.powerset.filter fun W => W.Nonempty ∧ legal W
  have eqFam : GQ.fam E J M = family := by
    ext W
    unfold GQ.fam family
    exact ⟨fun h => Finset.mem_filter.mpr (Finset.mem_filter.mp h),
      fun h => Finset.mem_filter.mpr (Finset.mem_filter.mp h)⟩
  change (∑ x ∈ E ∩ B, w x) = f at hwf
  have hz' : GQ.Pack E (GQ.fam E J M) z := by
    rw [eqFam]
    exact hz
  have hzt' : GQ.score B (GQ.fam E J M) z = t := by
    rw [eqFam]
    exact hzt
  obtain ⟨a,ha,b,hb,c,hc,ga,gb,gc,hab,hac,hbc⟩ :=
    GQ.three hP hD hrep hok hz' hzt' hit hbound
  have bad : ∃ u ∈ D, ¬ GQ.good P E s u := by
    by_contra! hall
    have hf : ∀ j ∈ D, GQ.block P E s j ∈ GQ.fam E J M := by
      intro j hj
      exact GQ.mem_fam.mpr ⟨GQ.block_ne hP hD hj, hok j hj (hall j hj)⟩
    obtain ⟨z',hp,he⟩ := GQ.packBlocks hD hall hf
      (fun _ h => (GQ.mem_fam.mp h).2.1) B (show GQ.Valid E J M w from hw) (hrep w hw)
    have hle : GQ.score B (GQ.fam E J M) z' ≤ t := by
      rw [eqFam] at hp ⊢
      exact hmax z' hp
    rw [he, hwf] at hle
    exact htf.not_ge hle
  obtain ⟨u,hu,gu⟩ := bad
  exact GQ.counting hD ha hb hc hu ga gb gc gu hab hac hbc
