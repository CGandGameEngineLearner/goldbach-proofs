import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Algebra.Polynomial.Roots

section
open Finset
open scoped Classical
noncomputable section
namespace CyclicSupport

abbrev Word (q n : ℕ) := Fin n → ZMod q

variable {q n : ℕ} [NeZero q]

def weight {X : Type} [Fintype X] (f : X → ℂ) : ℕ :=
  ∑ x, if f x ≠ 0 then 1 else 0

theorem weight_eq_card {X : Type} [Fintype X] (f : X → ℂ) :
    weight f = #{x | f x ≠ 0} := by
  simp only [weight, sum_boole, Nat.cast_id]

def wave (a x : Word q n) : ℂ := ZMod.stdAddChar (∑ i, a i * x i)

def synth (c : Word q n → ℂ) (x : Word q n) : ℂ := ∑ a, c a * wave a x

def box (a : Word q n) : ℕ := ∏ i, (q - (a i).val)

theorem one_variable (b : ZMod q → ℂ) (i : ZMod q)
    (hi : b i ≠ 0) (ht : ∀ j, b j ≠ 0 → j.val ≤ i.val) :
    q - i.val ≤ weight (fun u => ∑ j, b j * ZMod.stdAddChar (j * u)) := by
  let P : Polynomial ℂ := ∑ j, Polynomial.monomial j.val (b j)
  have hp : P ≠ 0 := by
    have hc : Polynomial.lcoeff ℂ i.val P = b i := by
      unfold P
      rw [map_sum, sum_eq_single i]
      · change (Polynomial.monomial i.val (b i)).coeff i.val = _
        simp [Polynomial.coeff_monomial]
      · intro j _ h
        change (Polynomial.monomial j.val (b j)).coeff i.val = 0
        have hij : j.val ≠ i.val := fun e => h (ZMod.val_injective q e)
        simp [Polynomial.coeff_monomial, Ne.symm hij]
      · simp
    intro h
    exact hi (by rw [← hc, h, map_zero])
  have hd : P.natDegree ≤ i.val := by
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro j _
    by_cases h : b j = 0
    · simp [h]
    exact (Polynomial.natDegree_monomial_le (b j)).trans (ht j h)
  have he (u : ZMod q) :
      P.eval (ZMod.stdAddChar u) = ∑ j, b j * ZMod.stdAddChar (j * u) := by
    unfold P
    rw [Polynomial.eval_finsetSum]
    refine sum_congr rfl fun j _ => ?_
    rw [Polynomial.eval_monomial, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul,
      ZMod.natCast_zmod_val]
  let f (u : ZMod q) := ∑ j, b j * ZMod.stdAddChar (j * u)
  let S := univ.filter fun u => ¬ f u ≠ 0
  have hs : S.card ≤ i.val := by
    rw [← card_image_of_injOn (f := ZMod.stdAddChar) ZMod.injective_stdAddChar.injOn]
    refine (Polynomial.card_le_degree_of_subset_roots (p := P) ?_).trans hd
    intro a ha
    obtain ⟨u,hu,rfl⟩ := mem_image.mp ha
    rw [Polynomial.mem_roots hp, Polynomial.IsRoot.def, he]
    exact not_not.mp (mem_filter.mp hu).2
  have h := card_filter_add_card_filter_not (s := univ) (fun u => f u ≠ 0)
  rw [card_univ, ZMod.card] at h
  change q - i.val ≤ weight f
  rw [weight_eq_card]
  change _ + S.card = q at h
  omega

def prepend (a : ZMod q) (b : Word q n) : Word q (n+1) := Fin.cons a b

private theorem split_synth (c : Word q (n+1) → ℂ) (x : Word q n) (u : ZMod q) :
    synth c (prepend u x) =
      ∑ j, synth (fun b => c (prepend j b)) x * ZMod.stdAddChar (j * u) := by
  unfold synth
  rw [← Equiv.sum_comp (Fin.consEquiv fun _ : Fin (n+1) => ZMod q), Fintype.sum_prod_type]
  refine sum_congr rfl ?_
  intro j _
  rw [sum_mul]
  refine sum_congr rfl ?_
  intro b _
  change c (prepend j b) * wave (prepend j b) (prepend u x) = _
  simp only [wave, prepend, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, AddChar.map_add_eq_mul]
  ring

theorem footprint (c : Word q n → ℂ) (hc : ∃ a, c a ≠ 0) :
    ∃ a, c a ≠ 0 ∧ box a ≤ weight (synth c) := by
  induction n with
  | zero =>
    obtain ⟨a,ha⟩ := hc
    refine ⟨a, ha, ?_⟩
    simp [box, weight, synth, wave]
    split
    · rename_i hz
      exact (ha ((congrArg c (Subsingleton.elim _ _)).trans hz)).elim
    · exact le_rfl
  | succ n ih =>
    let d (i : ZMod q) (b : Word q n) := c (prepend i b)
    let I := univ.filter fun i => ∃ b, d i b ≠ 0
    have hI : I.Nonempty := by
      obtain ⟨a,ha⟩ := hc
      refine ⟨a 0, mem_filter.mpr ⟨mem_univ _, Fin.tail a, ?_⟩⟩
      simpa [d, prepend] using ha
    obtain ⟨i,hi,hmax⟩ := exists_max_image I ZMod.val hI
    obtain ⟨b,hb,hbox⟩ := ih (d i) (mem_filter.mp hi).2
    refine ⟨prepend i b, hb, ?_⟩
    have hb' : box (prepend i b) = (q - i.val) * box b := by
      simp only [box, prepend, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    rw [hb']
    refine (Nat.mul_le_mul_left _ hbox).trans ?_
    unfold weight
    rw [← Equiv.sum_comp (Fin.consEquiv fun _ : Fin (n+1) => ZMod q), Fintype.sum_prod_type,
      sum_comm, mul_sum]
    refine sum_le_sum ?_
    intro x _
    change _ ≤ weight (fun u => synth c (prepend u x))
    by_cases hx : synth (d i) x ≠ 0
    · rw [ite_eq_left hx, mul_one]
      have he : (fun u => synth c (prepend u x)) =
          (fun u => ∑ j, synth (d j) x * ZMod.stdAddChar (j * u)) :=
        funext (split_synth c x)
      rw [he]
      apply one_variable (fun j => synth (d j) x) i hx
      intro j hj
      apply hmax j
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      by_contra! hf
      exact hj (by simp [synth, hf])
    · rw [ite_eq_right hx, mul_zero]
      exact Nat.zero_le _

end CyclicSupport
end
end

section
open Finset
open scoped Classical
noncomputable section
namespace CyclicSupport

variable {p n : ℕ} [Fact p.Prime]

def axisRow (F : Word p n → ZMod p) (x : Word p n) (i : Fin n) (t : ZMod p) : ZMod p :=
  F (x + Pi.single i t)

def Straight (f : ZMod p → ZMod p) : Prop :=
  ∃ s, ∀ t, f t = f 0 + s * t

def TwoLines (a b : ZMod p) (f : ZMod p → ZMod p) : Prop :=
  ∃ c d, ∀ t, f t = c + a * t ∨ f t = d + b * t

def Sees (f : ZMod p → ZMod p) (z t : ZMod p) : Prop := f t = f 0 + z * t

def Covers (F : Word p n → ZMod p) (L : Finset (ZMod p)) : Prop :=
  (∀ x i z t, t ≠ 0 → Sees (axisRow F x i) z t → z ∉ L) ∧
  ∀ x z, z ∉ L → ∀ t, t ≠ 0 → ∃! i, Sees (axisRow F x i) z t

private theorem two_intersections {f : ZMod p → ZMod p} {a c z s t : ZMod p}
    (hz : z ≠ a) (hs : Sees f z s) (ht : Sees f z t)
    (h1 : f s = c + a * s) (h2 : f t = c + a * t) : s = t := by
  unfold Sees at hs ht
  have h : (z-a)*(s-t) = 0 := by
    linear_combination h1 - h2 - hs + ht
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hz))

theorem two_lines_unique {f : ZMod p → ZMod p} {a b z s t : ZMod p} (hf : TwoLines a b f)
    (ha : z ≠ a) (hb : z ≠ b) (hs : s ≠ 0) (ht : t ≠ 0)
    (h1 : Sees f z s) (h2 : Sees f z t) : s = t := by
  obtain ⟨c,d,h⟩ := hf
  have h0 : Sees f z 0 := by simp [Sees]
  rcases h 0 with h0'|h0'
  · have imp {u} (hu : u ≠ 0) (hz : Sees f z u) : f u = d + b * u :=
      (h u).resolve_left fun h' => hu (two_intersections ha hz h0 h' h0')
    exact two_intersections hb h1 h2 (imp hs h1) (imp ht h2)
  · have imp {u} (hu : u ≠ 0) (hz : Sees f z u) : f u = c + a * u :=
      (h u).resolve_right fun h' => hu (two_intersections hb hz h0 h' h0')
    exact two_intersections ha h1 h2 (imp hs h1) (imp ht h2)

private theorem straight_sees {f : ZMod p → ZMod p} (hf : Straight f) {t z : ZMod p}
    (ht : t ≠ 0) (h : Sees f z t) : ∀ u, Sees f z u := by
  obtain ⟨s,hs⟩ := hf
  have he : s = z := mul_right_cancel₀ ht (add_left_cancel ((hs t).symm.trans h))
  exact he ▸ hs

variable {F : Word p n → ZMod p} {L : Finset (ZMod p)} {a b : ZMod p}

theorem cover_forces_straight (hn : n < p - 1) (hc : Covers F L)
    (hshape : ∀ x i, Straight (axisRow F x i) ∨ TwoLines a b (axisRow F x i))
    {x : Word p n} {i : Fin n} {z t : ZMod p} (ha : z ≠ a) (hb : z ≠ b)
    (ht : t ≠ 0) (hi : Sees (axisRow F x i) z t) : Straight (axisRow F x i) := by
  by_contra hbad
  have hcov := hc.2 x z (hc.1 x i z t ht hi)
  choose j hj using fun s : (ZMod p)ˣ => (hcov s s.ne_zero).exists
  have hnlin (s : (ZMod p)ˣ) : ¬ Straight (axisRow F x (j s)) := by
    intro h
    have hji := (hcov t ht).unique (straight_sees h s.ne_zero (hj s) t) hi
    exact hbad (hji ▸ h)
  have hinj : Function.Injective j := by
    intro s u h
    have hu := hj u
    rw [← h] at hu
    exact Units.ext (two_lines_unique ((hshape _ _).resolve_left (hnlin s)) ha hb
      s.ne_zero u.ne_zero (hj s) hu)
  have hcard := Fintype.card_le_of_injective j hinj
  rw [Fintype.card_units, ZMod.card, Fintype.card_fin] at hcard
  exact hn.not_ge hcard

private theorem shift_row (F : Word p n → ZMod p) (x : Word p n) (i : Fin n)
    (u v : ZMod p) : axisRow F (x + Pi.single i u) i v = axisRow F x i (u+v) := by
  simp [axisRow,Pi.single_add,add_assoc]

private theorem shift_straight {x : Word p n} {i : Fin n} {u : ZMod p}
    (h : Straight (axisRow F (x + Pi.single i u) i)) : Straight (axisRow F x i) := by
  obtain ⟨s,hs⟩ := h
  simp only [shift_row,add_zero] at hs
  have h0 := hs (-u)
  rw [add_neg_cancel] at h0
  refine ⟨s,fun t => ?_⟩
  have h1 := hs (t-u)
  rw [add_sub_cancel] at h1
  rw [h1,h0]
  ring

private theorem all_one_line {f : ZMod p → ZMod p} {c a : ZMod p}
    (h : ∀ t, f t = c + a * t) : Straight f := by
  exact ⟨a,fun t => by simpa [h 0] using h t⟩

theorem common_branches_straight (hn : n < p - 1) (hc : Covers F L)
    (hshape : ∀ x i, Straight (axisRow F x i) ∨ TwoLines a b (axisRow F x i))
    (x : Word p n) (i : Fin n) : Straight (axisRow F x i) := by
  by_contra hbad
  obtain ⟨c,d,h⟩ := (hshape x i).resolve_left hbad
  let f := axisRow F x i
  obtain ⟨u,hu⟩ := not_forall.mp (show ¬∀ u, f u = c + a*u from fun hh =>
    hbad (all_one_line hh))
  obtain ⟨v,hv⟩ := not_forall.mp (show ¬∀ v, f v = d + b*v from fun hh =>
    hbad (all_one_line hh))
  have hu' : f u = d + b*u := (h u).resolve_left hu
  have hv' : f v = c + a*v := (h v).resolve_right hv
  have hne : v-u ≠ 0 := sub_ne_zero.mpr (fun eq => hu (eq ▸ hv'))
  let z := (f v - f u)/(v-u)
  have hz : z*(v-u) = f v - f u := div_mul_cancel₀ _ hne
  have ha : z ≠ a := by
    intro eq
    rw [eq] at hz
    apply hu
    linear_combination hz + hv'
  have hb : z ≠ b := by
    intro eq
    rw [eq] at hz
    apply hv
    linear_combination hu' - hz
  have hit : Sees (axisRow F (x + Pi.single i u) i) z (v-u) := by
    rw [Sees,shift_row,shift_row,add_zero,add_sub_cancel,hz]
    exact (add_sub_cancel _ _).symm
  exact hbad (shift_straight (cover_forces_straight hn hc hshape ha hb hne hit))

theorem axis_separates (hc : Covers F L) (h0 : 0 ∈ L)
    (x : Word p n) (j : Fin n) (u : ZMod p) (he : F (x + Pi.single j u) = F x) : u = 0 := by
  by_contra hu
  exact hc.1 x j 0 u hu (by simp [Sees,axisRow,he]) h0

private theorem same_slope (hc : Covers F L) (h0 : 0 ∈ L)
    (s : Word p n → Fin n → ZMod p)
    (hs : ∀ x i t, F (x + Pi.single i t) = F x + s x i * t)
    (i j : Fin n) (x : Word p n) (u : ZMod p) : s (x + Pi.single j u) i = s x i := by
  by_contra hb
  let y := x + Pi.single j u
  let t := (F x - F y)/(s y i - s x i)
  have ht : t * (s y i - s x i) = F x - F y := div_mul_cancel₀ _ (sub_ne_zero.mpr hb)
  have hxy : F (y + Pi.single i t) = F (x + Pi.single i t) := by
    rw [hs y i t,hs x i t]
    linear_combination ht
  have hu := axis_separates hc h0 (x + Pi.single i t) j u (by
    rw [add_right_comm]
    exact hxy)
  exact hb (by simp [hu])

private theorem sum_single_eq (x : Word p n) :
    ∑ i, (Pi.single i (x i) : Word p n) = x := by
  funext j
  simp [Pi.single_apply]

theorem axes_affine (hc : Covers F L) (h0 : 0 ∈ L)
    (hlin : ∀ x i, Straight (axisRow F x i)) :
    ∃ c : Word p n, ∀ x, F x = F 0 + ∑ i, c i * x i := by
  choose s hs using hlin
  simp only [axisRow,Pi.single_zero,add_zero] at hs
  have stable (i : Fin n) (x : Word p n) (I : Finset (Fin n)) :
      s (∑ j ∈ I, Pi.single j (x j)) i = s 0 i := by
    induction I using Finset.induction_on with
    | empty => simp
    | @insert j I hj ih =>
      rw [sum_insert hj,add_comm,same_slope hc h0 s hs,ih]
  have constant (x : Word p n) (i : Fin n) : s x i = s 0 i := by
    simpa only [sum_single_eq] using stable i x univ
  have parts (x : Word p n) (I : Finset (Fin n)) :
      F (∑ i ∈ I, Pi.single i (x i)) = F 0 + ∑ i ∈ I, s 0 i * x i := by
    induction I using Finset.induction_on with
    | empty => simp
    | @insert i I hi ih =>
      rw [sum_insert hi,add_comm,hs,constant,ih,sum_insert hi]
      ring
  exact ⟨s 0,fun x => by simpa only [sum_single_eq] using parts x univ⟩

theorem common_branches_affine (hn : n < p - 1) (hc : Covers F L) (h0 : 0 ∈ L)
    (hshape : ∀ x i, Straight (axisRow F x i) ∨ TwoLines a b (axisRow F x i)) :
    ∃ c : Word p n, ∀ x, F x = F 0 + ∑ i, c i * x i :=
  axes_affine hc h0 (common_branches_straight hn hc hshape)

theorem small_intersection {p r k s : ℤ}
    (hr : p+2 ≤ 3*r) (hs : s*s ≤ 4*p) (hk : 4*k ≤ p-3+s) : k < r := by
  nlinarith [sq_nonneg (s-6)]

end CyclicSupport
end
end

section
open Finset
open scoped Classical
noncomputable section
namespace CyclicSupport

variable {p n : ℕ} [Fact p.Prime]

def axisTrace (F : Word p n → ZMod p) (x : Word p n) (i : Fin n) (t : ZMod p) :=
  axisRow F x i t - F x

def AllowedAxis (L : Finset (ZMod p)) (f : ZMod p → ZMod p) : Prop :=
  f 0 = 0 ∧ ∀ l ∈ L, Function.Injective (fun t => f t - l*t)

def HasSection (L : Finset (ZMod p)) (S : (ZMod p → ZMod p) → Prop)
    (f : ZMod p → ZMod p) (u : ZMod p) : Prop :=
  ∃ H : ZMod p → ZMod p → ZMod p,
    H 0 = f ∧ H 1 0 = u ∧
    (∀ y, S (fun x => H y x - H y 0)) ∧
    (∀ x, ∀ l ∈ L, Function.Injective (fun y => H y x - l*y)) ∧
    ∀ k, Function.Injective (fun y => H y (k-y))

def Needed (L : Finset (ZMod p)) (S : (ZMod p → ZMod p) → Prop) (f : ZMod p → ZMod p) :=
  ∀ u, u ∉ L → u ≠ f 1 → HasSection L S f u

variable {F : Word p n → ZMod p} {L : Finset (ZMod p)}

theorem axis_trace_allowed (hc : Covers F L) (x : Word p n) (i : Fin n) :
    AllowedAxis L (axisTrace F x i) := by
  refine ⟨by simp [axisTrace,axisRow],fun l hl s t h => ?_⟩
  by_contra hn
  apply hc.1 (x + Pi.single i t) i l (s-t) (sub_ne_zero.mpr hn) _ hl
  simp only [axisTrace,axisRow] at h
  simp only [Sees,axisRow,Pi.single_zero,add_zero,add_assoc,← Pi.single_add,add_sub_cancel]
  linear_combination h

theorem axes_different (hc : Covers F L) (x : Word p n) {i j : Fin n} (hij : i ≠ j)
    {t : ZMod p} (ht : t ≠ 0) : F (x + Pi.single i t) ≠ F (x + Pi.single j t) := by
  intro h
  let z := (F (x + Pi.single i t) - F x)/t
  have hi : Sees (axisRow F x i) z t := by
    simp [Sees,axisRow,z,div_mul_cancel₀ _ ht]
  have hj : Sees (axisRow F x j) z t := by
    simp [Sees,axisRow,z,div_mul_cancel₀ _ ht,h]
  exact hij ((hc.2 x z (hc.1 _ _ _ _ ht hi) t ht).unique hi hj)

theorem two_axis_required (hc : Covers F L)
    {S : (ZMod p → ZMod p) → Prop} (hs : ∀ x i, S (axisTrace F x i))
    (x : Word p n) (i : Fin n) : Needed L S (axisTrace F x i) := by
  intro u hu hneq
  obtain ⟨j,hj,_⟩ := hc.2 x u hu 1 one_ne_zero
  have hv : F (x + Pi.single j 1) = F x + u := by simpa [Sees,axisRow] using hj
  have hji : j ≠ i := by
    rintro rfl
    exact hneq (by simp [axisTrace,axisRow,hv])
  let H := fun y z => F (x + Pi.single j y + Pi.single i z) - F x
  refine ⟨H, ?_,?_,?_,?_,?_⟩
  · funext z
    simp [H,axisTrace,axisRow]
  · simp [H,hv]
  · intro y
    have h0 : (fun z => H y z - H y 0) = axisTrace F (x + Pi.single j y) i := by
      funext z
      simp [H,axisTrace,axisRow]
    rw [h0]
    exact hs _ _
  · intro z l hl s t he
    apply (axis_trace_allowed hc (x + Pi.single i z) j).2 l hl
    simp only [H] at he
    simp only [axisTrace,axisRow]
    rw [add_right_comm x (Pi.single i z) (Pi.single j s), add_right_comm x (Pi.single i z) (Pi.single j t)]
    linear_combination he
  · intro k s t he
    by_contra hn
    let base := x + Pi.single j t + Pi.single i (k-s)
    apply axes_different hc base hji (sub_ne_zero.mpr hn)
    have ha : base + Pi.single j (s-t) = x + Pi.single j s + Pi.single i (k-s) := by
      unfold base
      rw [add_right_comm,add_assoc x,← Pi.single_add,add_sub_cancel]
    have hb : base + Pi.single i (s-t) = x + Pi.single j t + Pi.single i (k-t) := by
      unfold base
      rw [add_assoc,← Pi.single_add,show k-s+(s-t) = k-t by ring]
    rw [ha,hb]
    simpa [H] using he

theorem section_sieve (hc : Covers F L)
    (S : ℕ → (ZMod p → ZMod p) → Prop)
    (h0 : ∀ f, AllowedAxis L f → S 0 f)
    (hstep : ∀ k f, S k f → Needed L (S k) f → S (k+1) f) :
    ∀ k x i, S k (axisTrace F x i) := by
  intro k
  induction k with
  | zero => exact fun x i => h0 _ (axis_trace_allowed hc x i)
  | succ k ih => exact fun x i => hstep k _ (ih x i) (two_axis_required hc ih x i)

theorem section_affine (hc : Covers F L) (hz : 0 ∈ L)
    (S : ℕ → (ZMod p → ZMod p) → Prop)
    (h0 : ∀ f, AllowedAxis L f → S 0 f)
    (hstep : ∀ k f, S k f → Needed L (S k) f → S (k+1) f)
    (m : ℕ) (hl : ∀ f, S m f → ∃ c, ∀ t, f t = c*t) :
    ∃ c : Word p n, ∀ x, F x = F 0 + ∑ i, c i * x i := by
  apply axes_affine hc hz
  intro x i
  obtain ⟨c,he⟩ := hl _ (section_sieve hc S h0 hstep m x i)
  refine ⟨c, fun t => ?_⟩
  have ht := sub_eq_iff_eq_add.mp (he t)
  rw [ht,add_comm]
  simp [axisRow]

end CyclicSupport
end
end

theorem Conjectures.ArxivProblems.IteratedAxisSectionRigidity :
  (by
  classical
  exact ∀ (p n : ℕ) [Fact p.Prime], let X := Fin n → ZMod p
    ∀ (F : X → ZMod p) (L : Finset (ZMod p)),
    let sees := fun (x : X) (i : Fin n) (z t : ZMod p) =>
      F (x + (Pi.single i t : X)) = F (x + (Pi.single i (0:ZMod p) : X)) + z*t
    (∀ x i z t, t ≠ 0 → sees x i z t → z ∉ L) →
    (∀ x z, z ∉ L → ∀ t, t ≠ 0 → ∃! i, sees x i z t) →
    0 ∈ L → ∀ S : ℕ → (ZMod p → ZMod p) → Prop,
    (∀ f, (f 0 = 0 ∧ ∀ l ∈ L, Function.Injective (fun t => f t - l*t)) → S 0 f) →
    (∀ k f, S k f → (∀ u, u ∉ L → u ≠ f 1 →
       ∃ H : ZMod p → ZMod p → ZMod p, H 0 = f ∧ H 1 0 = u ∧
        (∀ y, S k (fun x => H y x - H y 0)) ∧
        (∀ x, ∀ l ∈ L, Function.Injective (fun y => H y x - l*y)) ∧
        ∀ b, Function.Injective (fun y => H y (b-y))) → S (k+1) f) →
    ∀ m : ℕ, (∀ f, S m f → ∃ c, ∀ t, f t = c*t) →
    ∃ c : X, ∀ x, F x = F 0 + ∑ i, c i * x i) := by
  classical
  intro p n _ X F L sees out uniq hz S start step m last
  exact CyclicSupport.section_affine (F:=F) (L:=L) ⟨out,uniq⟩ hz S start step m last
