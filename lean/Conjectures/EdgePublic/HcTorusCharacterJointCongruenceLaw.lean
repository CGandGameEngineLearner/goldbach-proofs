import Mathlib

open Finset MeasureTheory
open scoped ENNReal
noncomputable section
namespace AQ

variable {p N r h : ℕ} {G : Type} [AddCommGroup G]

def lower (p n : ℕ) := (n - 1) / p + 1

lemma lower_lt (hp : p.Prime) {n : ℕ} (hn : 1 < n) : lower p n < n := by
  have := Nat.div_lt_self (show 0 < n - 1 by omega) hp.one_lt
  unfold lower
  omega

structure Flag (G : Type) [AddCommGroup G] (p N : ℕ) where
  V : ℕ → AddSubgroup G
  one : V 1 = ⊤
  anti : Antitone V
  step : ∀ n, 1 < n → n ≤ N → ∀ x : G, (p : ℤ) • x ∈ V n ↔ x ∈ V (lower p n)

def row (a : Fin r → ℤ) : (Fin r → G) →+ G where
  toFun x := ∑ j, a j • x j
  map_zero' := by simp
  map_add' x y := by simp [smul_add, sum_add_distrib]

def sol (L : Flag G p N) (a : Fin h → Fin r → ℤ) (n : Fin h → ℕ) :
    AddSubgroup (Fin r → G) := by
  refine ⟨⟨⟨{x | ∀ i, row (a i) x ∈ L.V (n i)}, ?_⟩, ?_⟩, ?_⟩
  · intro x y hx hy i
    rw [map_add]
    exact (L.V _).add_mem (hx i) (hy i)
  · intro i; simp
  · intro x hx i
    rw [map_neg]
    exact (L.V _).neg_mem (hx i)

lemma scale_row (c : ℤ) (a : Fin r → ℤ) (x : Fin r → G) :
    row (fun j => c * a j) x = c • row a x := by
  simp [row, Finset.smul_sum, mul_smul]

lemma killed (L : Flag G p N) (hp : p.Prime) (n : ℕ) (hn : n ≤ N) (x : G) :
    (p : ℤ)^n • x ∈ L.V n := by
  induction n with
  | zero => exact L.anti (Nat.zero_le 1) (by rw [L.one]; trivial)
  | succ n ih =>
    by_cases h : 1 < n + 1
    · rw [pow_succ', mul_smul, L.step _ h hn]
      exact L.anti (Nat.le_of_lt_succ (lower_lt hp h)) (ih (by omega))
    · rw [show n + 1 = 1 by omega, L.one]; trivial

def elim (a : Fin h → Fin r → ℤ) (i : Fin h) (j : Fin r) (l : Fin h) (t : Fin r) :=
  a i j * a l t - a l j * a i t

lemma pivot (L : Flag G p N) (hp : p.Prime) (a : Fin h → Fin r → ℤ)
    (n : Fin h → ℕ) (i : Fin h) (j : Fin r) (hc : ¬ (p : ℤ) ∣ a i j)
    (hm : ∀ l, n l ≤ n i) (hn : n i ≤ N) :
    (sol L a n).index = (L.V (n i)).index *
      (sol L (elim a i j) (Function.update n i 1)).index := by
  let B := sol L (elim a i j) (Function.update n i 1)
  let f := row (G := G) (a i)
  let H := L.V (n i)
  obtain ⟨u, v, huv⟩ := ((Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr hc).pow_left (m := n i)
  have split (x : G) : u • ((p : ℤ)^(n i) • x) + v • (a i j • x) = x := by
    rw [← mul_smul, ← mul_smul, ← add_smul, huv, one_smul]
  have hkill (x : G) := H.zsmul_mem (killed L hp _ hn x) u
  have he (l : Fin h) (x : Fin r → G) :
      row (elim a i j l) x = a i j • row (a l) x - a l j • f x := by
    simp [elim, row, f, sub_smul, mul_smul, Finset.smul_sum, sum_sub_distrib]
  have eq : sol L a n = H.comap f ⊓ B := by
    ext x
    constructor
    · intro hx
      refine ⟨hx i, fun l => ?_⟩
      by_cases hl : l = i
      · rw [hl, Function.update_self, L.one]; trivial
      rw [Function.update_of_ne hl, he]
      exact (L.V _).sub_mem ((L.V _).zsmul_mem (hx l) _) ((L.V _).zsmul_mem (L.anti (hm l) (hx i)) _)
    · rintro ⟨hx, hb⟩ l
      by_cases hl : l = i
      · subst l; exact hx
      have ht := hb l
      rw [Function.update_of_ne hl, he] at ht
      have hg := (L.V (n l)).add_mem ht ((L.V _).zsmul_mem (L.anti (hm l) hx) (a l j))
      rw [sub_add_cancel] at hg
      have hsum := (L.V (n l)).add_mem (L.anti (hm l) (hkill (row (a l) x))) ((L.V _).zsmul_mem hg v)
      rwa [split] at hsum
  have full : H ⊔ B.map f = ⊤ := by
    apply top_unique
    intro x _
    refine AddSubgroup.mem_sup.mpr ⟨_, hkill x, _, ?_, split x⟩
    refine ⟨Pi.single j (v • x), fun l => ?_, ?_⟩
    · simp [row, Pi.single_apply, smul_ite, elim, mul_comm (a i j) (a l j)]
    · simp [f, row, Pi.single_apply, smul_ite, smul_comm (a i j) v]
  rw [eq, AddSubgroup.index_inf, AddSubgroup.relIndex_comap, ← AddSubgroup.relIndex_sup_left,
    full, AddSubgroup.relIndex_top_right]

lemma reduce (L : Flag G p N) (a : Fin h → Fin r → ℤ) (n : Fin h → ℕ)
    (i : Fin h) (b : Fin r → ℤ) (hb : ∀ j, a i j = (p : ℤ) * b j)
    (hi : 1 < n i) (hn : n i ≤ N) :
    sol L a n = sol L (Function.update a i b) (Function.update n i (lower p (n i))) := by
  ext x
  change (∀ l, _) ↔ ∀ l, _
  apply forall_congr'
  intro l
  by_cases hl : l = i
  · subst l
    rw [Function.update_self, Function.update_self, show a i = _ from funext hb, scale_row, L.step _ hi hn]
  · rw [Function.update_of_ne hl, Function.update_of_ne hl]


lemma law {R : Type} [AddCommGroup R] (hp : p.Prime) (L : Flag G p N)
    (D : Finset ℕ) (J : ℕ → Flag R p N) (e : ℕ)
    (hV : ∀ m, 1 ≤ m → m ≤ N → ((L.V m).index : ℝ) =
      ∏ d ∈ D, ((J d |>.V m).index : ℝ)^e)
    (a : Fin h → Fin r → ℤ) (n : Fin h → ℕ) (hn : ∀ i, 1 ≤ n i) (hu : ∀ i, n i ≤ N) :
    ((sol L a n).index : ℝ) = ∏ d ∈ D, ((sol (J d) a n).index : ℝ)^e := by
  classical
  by_cases ha : ∀ i, n i = 1
  · have triv {A : Type} [AddCommGroup A] (P : Flag A p N) : sol P a n = ⊤ := by
      apply top_unique
      intro x _ i
      rw [ha i, P.one]
      trivial
    simp [triv]
  obtain ⟨l, hl⟩ := not_forall.mp ha
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image univ n ⟨l, mem_univ _⟩
  have hm (k) := hi k (mem_univ _)
  have hi' : 1 < n i := lt_of_lt_of_le (lt_of_le_of_ne (hn l) (Ne.symm hl)) (hm l)
  have ub (m : ℕ) (hm' : m < n i) (k) : Function.update n i m k ≤ N := by
    by_cases hki : k = i
    · subst k; rw [Function.update_self]; exact hm'.le.trans (hu _)
    rw [Function.update_of_ne hki]; exact hu _
  have lb (m : ℕ) (hm' : 1 ≤ m) (k) : 1 ≤ Function.update n i m k := by
    by_cases hki : k = i
    · subst k; rwa [Function.update_self]
    rw [Function.update_of_ne hki]; exact hn _
  have smaller (m : ℕ) (hm' : m < n i) : ∑ k, Function.update n i m k < ∑ k, n k := by
    apply sum_lt_sum _ ⟨i, mem_univ _, by simpa using hm'⟩
    intro k _
    by_cases hki : k = i
    · subst k; simpa using hm'.le
    rw [Function.update_of_ne hki]
  by_cases hc : ∀ j, (p : ℤ) ∣ a i j
  · choose b hb using hc
    have hd := lower_lt hp hi'
    simp only [reduce _ a n i b hb hi' (hu i)]
    exact law hp L D J e hV _ _ (lb _ (Nat.le_add_left 1 _)) (ub _ hd)
  obtain ⟨j, hj⟩ := not_forall.mp hc
  simp only [pivot _ hp a n i j hj hm (hu i), Nat.cast_mul, mul_pow, prod_mul_distrib]
  rw [hV _ (hn i) (hu i), law hp L D J e hV (elim a i j) _ (lb 1 le_rfl) (ub 1 hi')]
termination_by ∑ k, n k
decreasing_by
  · exact smaller _ hd
  · exact smaller _ hi'

def digits (p N d m : ℕ) : ℕ := ∑ b ∈ range N, if d * p^b < m then 1 else 0

lemma digits_le (p N d m : ℕ) : digits p N d m ≤ N := by
  unfold digits
  calc
    _ ≤ ∑ _b ∈ range N, 1 := sum_le_sum fun b _ => by split <;> omega
    _ = _ := by simp

lemma digits_mono (p N d : ℕ) : Monotone (digits p N d) := by
  intro m n hmn
  exact sum_le_sum fun b _ => by split_ifs <;> omega

lemma digits_zero (hp : p.Prime) {m d : ℕ} (hm : m ≤ d) : digits p N d m = 0 := by
  apply sum_eq_zero
  intro b _
  exact ite_eq_right (not_lt.mpr (hm.trans (Nat.le_mul_of_pos_right d (pow_pos hp.pos b))))

lemma digits_step (hp : p.Prime) {m d : ℕ} (hm : 1 < m) (hn : m ≤ N) (hd : 0 < d) :
    digits p N d m = digits p N d (lower p m) + if d < m then 1 else 0 := by
  have eq (b : ℕ) : d * p^(b+1) < m ↔ d * p^b < lower p m := by
    rw [pow_succ, ← mul_assoc, lower, Nat.lt_succ_iff, Nat.le_div_iff_mul_le hp.pos]
    omega
  have e : ¬ d * p^N < m :=
    not_lt.mpr (hn.trans ((Nat.lt_pow_self hp.one_lt).le.trans (Nat.le_mul_of_pos_left _ hd)))
  have t := sum_range_succ' (fun b => if d * p^b < m then (1 : ℕ) else 0) N
  rw [sum_range_succ, ite_eq_right e, add_zero] at t
  simpa only [digits, eq, pow_zero, mul_one] using t


def layer (p N d m : ℕ) : AddSubgroup (ZMod (p^N)) :=
  (ZMod.castHom (pow_dvd_pow p (digits_le p N d m)) (ZMod (p ^ digits p N d m))).toAddMonoidHom.ker

lemma layer_nat (p N d m x : ℕ) :
    (x : ZMod (p^N)) ∈ layer p N d m ↔ p ^ digits p N d m ∣ x := by
  rw [layer, AddMonoidHom.mem_ker]
  change ZMod.castHom (pow_dvd_pow p (digits_le p N d m)) (ZMod (p^digits p N d m)) (x : ZMod (p^N)) = 0 ↔ _
  rw [map_natCast, ZMod.natCast_eq_zero_iff]

lemma layer_index (p N d m : ℕ) : (layer p N d m).index = p ^ digits p N d m := by
  rw [layer, AddSubgroup.index_ker, AddMonoidHom.range_eq_top.mpr (ZMod.castHom_surjective (pow_dvd_pow p (digits_le p N d m)))]
  simp

def modular (hp : p.Prime) (N d : ℕ) : Flag (ZMod (p^N)) p N where
  V := layer p N (max d 1)
  one := by
    have : NeZero (p^N) := ⟨pow_ne_zero _ hp.ne_zero⟩
    apply top_unique
    intro x _
    rw [← x.natCast_zmod_val, layer_nat, digits_zero hp (le_max_right _ _), pow_zero]
    exact one_dvd _
  anti := by
    have : NeZero (p^N) := ⟨pow_ne_zero _ hp.ne_zero⟩
    intro m n hmn x
    rw [← x.natCast_zmod_val, layer_nat, layer_nat]
    exact dvd_trans (pow_dvd_pow p (digits_mono p N _ hmn))
  step := by
    have : NeZero (p^N) := ⟨pow_ne_zero _ hp.ne_zero⟩
    intro m hm hn x
    rw [← x.natCast_zmod_val, natCast_zsmul, nsmul_eq_mul, ← Nat.cast_mul, layer_nat, layer_nat]
    by_cases hd : max d 1 < m
    · rw [digits_step hp hm hn (by omega : 0 < max d 1), ite_eq_left hd, pow_succ',
        Nat.mul_dvd_mul_iff_left hp.pos]
    · rw [digits_zero hp (le_of_not_gt hd), digits_zero hp ((lower_lt hp hm).le.trans (le_of_not_gt hd))]
      simp

lemma layer_iff (hp : p.Prime) (d m : ℕ) (x : ZMod (p^N)) :
    x ∈ layer p N d m ↔ (p : ZMod (p^N)) ^ (N - digits p N d m) * x = 0 := by
  have : NeZero (p^N) := ⟨pow_ne_zero _ hp.ne_zero⟩
  rw [← x.natCast_zmod_val, layer_nat, ← Nat.cast_pow, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
  have hd := digits_le p N d m
  have eq : p^N = p^(N - digits p N d m) * p^digits p N d m := by
    rw [← pow_add, Nat.sub_add_cancel hd]
  exact (show p^digits p N d m ∣ x.val ↔ p^N ∣ p^(N - digits p N d m) * x.val by
    conv_rhs => lhs; rw [eq]
    rw [Nat.mul_dvd_mul_iff_left (pow_pos hp.pos _)])


def good (p N : ℕ) := (range (N+1)).filter fun d => 0 < d ∧ ¬ p ∣ d

lemma good_pos {d : ℕ} (hd : d ∈ good p N) : 0 < d := (mem_filter.mp hd).2.1

lemma digit_inc (hp : p.Prime) {m : ℕ} (hm : 0 < m) (hn : m < N) :
    ∑ d ∈ good p N, ∑ b ∈ range N, (if d * p^b = m then 1 else 0 : ℕ) = 1 := by
  obtain ⟨b, d, hd, he⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm.ne' p hp.ne_one
  have hd' : 0 < d := Nat.pos_of_ne_zero (fun h => hd (h ▸ dvd_zero p))
  have hdN : d ≤ m := he ▸ Nat.le_mul_of_pos_left d (pow_pos hp.pos b)
  have hb : b < m := lt_of_lt_of_le (Nat.lt_pow_self hp.one_lt)
    (by rw [he]; exact Nat.le_mul_of_pos_right _ hd')
  have hdg : d ∈ good p N := mem_filter.mpr ⟨mem_range.mpr (by omega), hd', hd⟩
  rw [sum_eq_single_of_mem d hdg]
  · rw [sum_eq_single_of_mem b (mem_range.mpr (hb.trans hn)), mul_comm d, ← he, ite_eq_left rfl]
    intro c _ hcb
    apply ite_eq_right
    intro h
    rw [he, mul_comm (p^b)] at h
    exact hcb (Nat.pow_right_injective hp.one_lt (Nat.eq_of_mul_eq_mul_left hd' h))
  · intro a ha had
    apply sum_eq_zero
    intro c _
    apply ite_eq_right
    intro h
    rw [mul_comm] at h
    have ha' := Nat.ordCompl_pow_mul_of_not_dvd c hp (mem_filter.mp ha).2.2
    rw [h, he, Nat.ordCompl_pow_mul_of_not_dvd b hp hd] at ha'
    exact had ha'.symm

lemma digit_total (hp : p.Prime) (m : ℕ) (hm : 1 ≤ m) (hn : m ≤ N) :
    ∑ d ∈ good p N, digits p N d m = m - 1 := by
  induction m, hm using Nat.le_induction with
  | base =>
    rw [sum_eq_zero (fun d h => digits_zero hp (good_pos h)), Nat.sub_self]
  | succ m hm ih =>
    have hadd (d) : digits p N d (m+1) =
        digits p N d m + ∑ b ∈ range N, (if d * p^b = m then 1 else 0 : ℕ) := by
      rw [digits, digits, ← sum_add_distrib]
      exact sum_congr rfl fun b _ => by split_ifs <;> omega
    simp only [hadd, sum_add_distrib, ih (by omega), digit_inc hp hm hn]
    omega


lemma mass {X : Type} [MeasurableSpace X] (μ : Measure X) (H : AddSubgroup G)
    (φ : G → X) (inj : Function.Injective φ) (τ : G → X → X)
    (pres : ∀ a, MeasurePreserving (τ a) μ μ)
    (act : ∀ a b, τ a (φ b) = φ (a+b)) (inv : ∀ a x, τ a (τ (-a) x) = x)
    {S : Set X} (hs : MeasurableSet S) (im : S = φ '' H)
    (hf : μ (Set.range φ) ≠ ∞) (hfin : H.index ≠ 0 ∨ μ S ≠ 0) :
    (μ (Set.range φ)).toReal = H.index * (μ S).toReal := by
  classical
  let f := QuotientAddGroup.mk' H
  choose rep hr using QuotientAddGroup.mk'_surjective H
  let T (z : G ⧸ H) := τ (-rep z) ⁻¹' S
  have hT (z) : MeasurableSet (T z) := (pres _).measurable hs
  have mt (z) : μ (T z) = μ S := (pres _).measure_preimage hs.nullMeasurableSet
  have eq (z) (x : X) : x ∈ T z ↔ ∃ y, φ y = x ∧ f y = z := by
    change τ _ x ∈ S ↔ _
    rw [im]
    constructor
    · rintro ⟨u, hu, hux⟩
      refine ⟨rep z + u, ?_, ?_⟩
      · rw [← act, hux, inv]
      · have hz : f u = 0 := (QuotientAddGroup.eq_zero_iff u).mpr hu
        rw [map_add, hz, add_zero]
        exact hr z
    · rintro ⟨u, rfl, hu⟩
      rw [act]
      exact ⟨_, QuotientAddGroup.eq.mp ((hr z).trans hu.symm), rfl⟩
  have dis : Pairwise (Function.onFun Disjoint T) := by
    intro z w hzw
    refine Set.disjoint_left.mpr fun x hx hy => ?_
    obtain ⟨u, hu, rfl⟩ := (eq _ _).mp hx
    obtain ⟨v, hv, rfl⟩ := (eq _ _).mp hy
    exact hzw (congrArg f (inj (hu.trans hv.symm)))
  have cover : Set.range φ = ⋃ z, T z := by
    ext x
    simp only [Set.mem_range, Set.mem_iUnion, eq]
    exact ⟨fun ⟨y, hy⟩ => ⟨_, y, hy, rfl⟩, fun ⟨_, y, hy, _⟩ => ⟨y, hy⟩⟩
  have finite : Finite (G ⧸ H) := by
    rcases hfin with hi | hm
    · exact AddSubgroup.index_ne_zero_iff_finite.mp hi
    by_contra! h
    let g := Infinite.natEmbedding (G ⧸ H)
    have le : μ (⋃ n, T (g n)) ≤ μ (Set.range φ) := by
      rw [cover]
      exact measure_mono (Set.iUnion_subset fun n => Set.subset_iUnion T (g n))
    rw [measure_iUnion (dis.comp_of_injective g.injective) (fun _ => hT _)] at le
    simp only [mt, ENNReal.tsum_const_eq_top_of_ne_zero hm] at le
    exact hf (top_unique le)
  let := Fintype.ofFinite (G ⧸ H)
  have nt (z) : μ (T z) ≠ ∞ :=
    ne_top_of_le_ne_top hf (measure_mono (by rw [cover]; exact Set.subset_iUnion T z))
  rw [cover, ← measureReal_def, measureReal_iUnion_fintype dis hT nt, AddSubgroup.index_eq_card]
  simp [measureReal_def, mt, Nat.card_eq_fintype_card]


section Field
variable {F : Type} [NontriviallyNormedField F] [IsUltrametricDist F]

structure Data (F : Type) [NontriviallyNormedField F] where
  π : F
  pos : 0 < ‖π‖
  small : ‖π‖ < 1
  disc : ∀ x : F, x ≠ 0 → ∃ k : ℤ, ‖x‖ = ‖π‖ ^ k

namespace Data
variable (K : Data F)

lemma norm_one_of_close {x : F} (hx : ‖x - 1‖ ≤ ‖K.π‖) : ‖x‖ = 1 := by
  have h := IsUltrametricDist.norm_add_le_max (x-1) 1
  rw [sub_add_cancel, norm_one, max_eq_right (hx.trans K.small.le)] at h
  have h' := IsUltrametricDist.norm_add_le_max (-(x-1)) x
  rw [neg_sub, sub_add_cancel, norm_one, ← neg_sub, norm_neg] at h'
  exact le_antisymm h ((le_max_iff.mp h').resolve_left (not_le.mpr (hx.trans_lt K.small)))

lemma close_mul {x y : F} {s : ℝ} (hx : ‖x‖ = 1)
    (hx' : ‖x-1‖ ≤ s) (hy : ‖y-1‖ ≤ s) : ‖x*y-1‖ ≤ s := by
  have h := IsUltrametricDist.norm_add_le_max (x*(y-1)) (x-1)
  rw [show x*(y-1)+(x-1) = x*y-1 by ring, norm_mul, hx, one_mul] at h
  exact h.trans (max_le hy hx')

omit [IsUltrametricDist F] in
lemma close_inv {x : F} {s : ℝ} (hx : ‖x‖ = 1) (hx' : ‖x-1‖ ≤ s) : ‖x⁻¹-1‖ ≤ s := by
  have hn : x ≠ 0 := norm_ne_zero_iff.mp (by rw [hx]; exact one_ne_zero)
  rw [show x⁻¹ - 1 = (1-x)*x⁻¹ by rw [sub_mul, one_mul, mul_inv_cancel₀ hn],
    norm_mul, norm_inv, hx, inv_one, mul_one, norm_sub_rev]
  exact hx'

def principal : Subgroup Fˣ where
  carrier := {u | ‖(u : F) - 1‖ ≤ ‖K.π‖}
  one_mem' := by simp
  mul_mem' {x y} hx hy := close_mul (K.norm_one_of_close hx) hx hy
  inv_mem' {x} hx := by
    change ‖((x⁻¹ : Fˣ) : F) - 1‖ ≤ _
    rw [Units.val_inv_eq_inv_val]
    exact close_inv (K.norm_one_of_close hx) hx

abbrev U := Additive K.principal

def val (x : K.U) : F := x.toMul.val.val

lemma injective : Function.Injective K.val := by
  intro x y he
  exact Additive.toMul.injective (Subtype.ext (Units.ext he))

lemma close (x : K.U) : ‖K.val x - 1‖ ≤ ‖K.π‖ := x.toMul.property
lemma norm_val (x : K.U) : ‖K.val x‖ = 1 := K.norm_one_of_close (K.close x)
lemma val_ne (x : K.U) : K.val x ≠ 0 := x.toMul.val.ne_zero
lemma val_add (x y : K.U) : K.val (x+y) = K.val x * K.val y := rfl
lemma val_neg (x : K.U) : K.val (-x) = (K.val x)⁻¹ := Units.val_inv_eq_inv_val _
lemma val_smul (a : ℤ) (x : K.U) : K.val (a • x) = K.val x ^ a :=
  Units.val_zpow_eq_zpow_val _ _

lemma val_row (a : Fin r → ℤ) (x : Fin r → K.U) :
    K.val (row a x) = ∏ j, K.val (x j) ^ a j := by
  change K.val (∑ j, a j • x j) = _
  induction (univ : Finset (Fin r)) using Finset.induction_on with
  | empty => rw [sum_empty, prod_empty]; rfl
  | @insert j s hj ih => rw [sum_insert hj, prod_insert hj, K.val_add, K.val_smul, ih]

lemma range_val : Set.range K.val = {x : F | ‖x-1‖ ≤ ‖K.π‖} := by
  ext x
  refine ⟨fun ⟨y, hy⟩ => hy ▸ K.close y, fun hx => ?_⟩
  have hn : x ≠ 0 := norm_ne_zero_iff.mp (by rw [K.norm_one_of_close hx]; exact one_ne_zero)
  exact ⟨Additive.ofMul (⟨Units.mk0 x hn, hx⟩ : K.principal), rfl⟩

def depth (m : ℕ) : AddSubgroup K.U := by
  refine ⟨⟨⟨{x | ‖K.val x - 1‖ ≤ ‖K.π‖ ^ m}, ?_⟩, ?_⟩, ?_⟩
  · intro x y hx hy
    exact close_mul (K.norm_val x) hx hy
  · change ‖(1 : F)-1‖ ≤ _
    simp [pow_nonneg K.pos.le]
  · intro x hx
    change ‖K.val (-x) - 1‖ ≤ _
    rw [K.val_neg]
    exact close_inv (K.norm_val x) hx

lemma lower_iff (hp : p.Prime) {m : ℕ} (hm : 1 < m) (x : K.U) :
    ‖K.val x - 1‖ ^ p ≤ ‖K.π‖ ^ m ↔ ‖K.val x - 1‖ ≤ ‖K.π‖ ^ lower p m := by
  by_cases hx : K.val x - 1 = 0
  · simp [hx, zero_pow hp.ne_zero, pow_nonneg K.pos.le]
  obtain ⟨k, hk⟩ := K.disc _ hx
  have h0 : 0 ≤ k := (zpow_le_zpow_iff_right_of_lt_one₀ K.pos K.small).mp
    (by rw [zpow_zero, ← hk]; exact (K.close x).trans K.small.le)
  lift k to ℕ using h0
  rw [hk, zpow_natCast, ← pow_mul, pow_le_pow_iff_right_of_lt_one₀ K.pos K.small,
    pow_le_pow_iff_right_of_lt_one₀ K.pos K.small, lower, Nat.succ_le_iff,
    Nat.div_lt_iff_lt_mul hp.pos]
  omega

def localFlag (hp : p.Prime) [CharP F p] (N : ℕ) : Flag K.U p N where
  V := K.depth
  one := by
    apply top_unique
    intro x _
    change ‖K.val x - 1‖ ≤ ‖K.π‖ ^ 1
    rw [pow_one]
    exact K.close x
  anti := fun _ _ h _ hx => le_trans hx ((pow_le_pow_iff_right_of_lt_one₀ K.pos K.small).mpr h)
  step := by
    intro m hm _ x
    have : Fact p.Prime := ⟨hp⟩
    change ‖K.val ((p : ℤ) • x) - 1‖ ≤ _ ↔ ‖K.val x - 1‖ ≤ _
    rw [K.val_smul, zpow_natCast, ← one_pow p (M := F), ← sub_pow_char, norm_pow, one_pow]
    exact K.lower_iff hp hm x


variable [MeasurableSpace F] [BorelSpace F] (ν : Measure F) [ν.IsAddHaarMeasure]

structure Normal (ν : Measure F) : Prop where
  unit : ν {x : F | ‖x‖ ≤ 1} = 1
  scale : ∀ a : F, a ≠ 0 → ∀ S : Set F, MeasurableSet S →
    ν ((fun x => a*x) '' S) = ENNReal.ofReal ‖a‖ * ν S

omit [IsUltrametricDist F] in
lemma level_vol (hv : Normal ν) (m : ℕ) :
    ν {x : F | ‖x-1‖ ≤ ‖K.π‖^m} = ENNReal.ofReal (‖K.π‖^m) := by
  have hp := pow_pos K.pos m
  have hn : K.π^m ≠ 0 := norm_ne_zero_iff.mp (by rw [norm_pow]; exact hp.ne')
  have hset : {x : F | ‖x-1‖ ≤ ‖K.π‖^m} =
      (fun x => x + (-1)) ⁻¹' ((fun x => K.π^m*x) '' {x : F | ‖x‖ ≤ 1}) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_image, ← sub_eq_add_neg]
    constructor
    · exact fun hx => ⟨(x-1) / K.π^m, by rwa [norm_div, norm_pow, div_le_one hp], mul_div_cancel₀ _ hn⟩
    · rintro ⟨y, hy, he⟩
      rw [← he, norm_mul, norm_pow]
      exact mul_le_of_le_one_right hp.le hy
  rw [hset, measure_preimage_add_right, hv.scale _ hn _ (measurableSet_le measurable_norm measurable_const),
    hv.unit, mul_one, norm_pow]

omit [ν.IsAddHaarMeasure] in
lemma unit_pres (hv : Normal ν) (x : K.U) :
    MeasurePreserving (fun y => K.val x * y) ν ν := by
  have hm : Measurable (fun y => K.val x * y) := (continuous_const.mul continuous_id).measurable
  refine ⟨hm, ?_⟩
  ext S hs
  have eq : (fun y => K.val x * y) ⁻¹' S = (fun y => (K.val x)⁻¹ * y) '' S := by
    ext y
    exact ⟨fun hy => ⟨_, hy, inv_mul_cancel_left₀ (K.val_ne x) y⟩,
      by rintro ⟨z, hz, rfl⟩; simpa [mul_inv_cancel_left₀ (K.val_ne x)] using hz⟩
  rw [Measure.map_apply hm hs, eq, hv.scale _ (inv_ne_zero (K.val_ne x)) _ hs,
    norm_inv, K.norm_val, inv_one, ENNReal.ofReal_one, one_mul]

lemma depth_index (hv : Normal ν) (m : ℕ) (hm : 1 ≤ m) :
    ((K.depth m).index : ℝ) = (‖K.π‖⁻¹)^(m-1) := by
  let S := {x : F | ‖x-1‖ ≤ ‖K.π‖^m}
  have hs : MeasurableSet S := measurableSet_le (continuous_id.sub continuous_const).norm.measurable measurable_const
  have im : S = K.val '' (K.depth m) := by
    ext x
    constructor
    · intro hx
      have hx' : x ∈ Set.range K.val := by
        rw [K.range_val]
        have hle := (pow_le_pow_iff_right_of_lt_one₀ K.pos K.small).mpr hm
        rw [pow_one] at hle
        exact le_trans hx hle
      obtain ⟨y, rfl⟩ := hx'
      exact ⟨y, hx, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact hy
  have hvol : ν (Set.range K.val) = ENNReal.ofReal ‖K.π‖ := by
    rw [K.range_val]; simpa using K.level_vol ν hv 1
  have hvS : ν S = ENNReal.ofReal (‖K.π‖^m) := K.level_vol ν hv _
  have h := mass ν (K.depth m) K.val K.injective (fun a y => K.val a * y)
    (K.unit_pres ν hv) K.val_add (fun a y => by rw [K.val_neg, mul_inv_cancel_left₀ (K.val_ne a)])
    hs im (by rw [hvol]; finiteness) (Or.inr (by rw [hvS]; exact (ENNReal.ofReal_pos.mpr (pow_pos K.pos m)).ne'))
  rw [hvol, hvS, ENNReal.toReal_ofReal K.pos.le, ENNReal.toReal_ofReal (pow_pos K.pos m).le] at h
  apply mul_right_cancel₀ (pow_pos K.pos m).ne'
  rw [← h, inv_pow, show ‖K.π‖^m = ‖K.π‖^(m-1)*‖K.π‖ by
    rw [← pow_succ, Nat.sub_add_cancel hm], inv_mul_cancel_left₀ (pow_pos K.pos _).ne']


variable [SecondCountableTopology F] [ProperSpace F]

omit [IsUltrametricDist F] in
lemma pi_normal (hv : Normal ν) (μ : Measure (Fin r → F)) [μ.IsAddHaarMeasure]
    (hμ : μ {x | ∀ j, ‖x j‖ ≤ 1} = 1) : μ = Measure.pi (fun _ : Fin r => ν) := by
  let P := Measure.pi (fun _ : Fin r => ν)
  have he := Measure.isAddLeftInvariant_eq_smul μ P
  have hP : P {x | ∀ j, ‖x j‖ ≤ 1} = 1 := by
    have hset : {x : Fin r → F | ∀ j, ‖x j‖ ≤ 1} =
        Set.univ.pi (fun _ => {x : F | ‖x‖ ≤ 1}) := by ext; simp
    rw [hset, Measure.pi_pi]
    simp [hv.unit]
  have h := hμ
  rw [he, smul_apply, hP, ENNReal.smul_def, smul_eq_mul, mul_one] at h
  have hc : μ.addHaarScalarFactor P = 1 := by exact_mod_cast h
  rw [he, hc, one_smul]

def coords (x : Fin r → K.U) (j : Fin r) := K.val (x j)

omit [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F] [ProperSpace F] in
lemma box_range : Set.range (K.coords (r := r)) =
    Set.univ.pi (fun _ => {x : F | ‖x-1‖ ≤ ‖K.π‖}) := by
  ext t
  rw [Set.mem_univ_pi]
  constructor
  · rintro ⟨x, rfl⟩ j; exact K.close (x j)
  · intro ht
    have h' (j) : t j ∈ Set.range K.val := by rw [K.range_val]; exact ht j
    choose x hx using h'
    exact ⟨x, funext hx⟩

def event (a : Fin h → Fin r → ℤ) (n : Fin h → ℕ) :=
  {t : Fin r → F | (∀ j, ‖t j - 1‖ ≤ ‖K.π‖) ∧
    ∀ i, ‖(∏ j, (t j)^(a i j))-1‖ ≤ ‖K.π‖^(n i)}

omit [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F] [ProperSpace F] in
lemma event_im (hp : p.Prime) [CharP F p] (N : ℕ)
    (a : Fin h → Fin r → ℤ) (n : Fin h → ℕ) :
    K.event a n = K.coords '' (sol (K.localFlag hp N) a n) := by
  ext t
  constructor
  · rintro ⟨ht, hc⟩
    have hr : t ∈ Set.range K.coords := by rw [K.box_range, Set.mem_univ_pi]; exact ht
    obtain ⟨x, rfl⟩ := hr
    refine ⟨x, fun i => ?_, rfl⟩
    change ‖K.val (row (a i) x) - 1‖ ≤ ‖K.π‖ ^ n i
    rw [K.val_row]
    exact hc i
  · rintro ⟨x, hx, rfl⟩
    refine ⟨fun j => K.close _, fun i => ?_⟩
    change ‖(∏ j, K.val (x j) ^ a i j) - 1‖ ≤ _
    rw [← K.val_row]
    exact hx i

omit [ProperSpace F] in
lemma event_meas (a : Fin h → Fin r → ℤ) (n : Fin h → ℕ) :
    MeasurableSet (K.event a n) := by
  unfold event
  rw [Set.ofPred_and, Set.ofPred_forall]
  refine MeasurableSet.inter (MeasurableSet.iInter fun j => measurableSet_le ?_ measurable_const) ?_
  · fun_prop
  · rw [Set.ofPred_forall]
    refine MeasurableSet.iInter fun i => measurableSet_le ?_ measurable_const
    fun_prop


lemma mass_event (hv : Normal ν) (μ : Measure (Fin r → F)) [μ.IsAddHaarMeasure]
    (hμ : μ {x | ∀ j, ‖x j‖ ≤ 1} = 1)
    (hp : p.Prime) [CharP F p] (N : ℕ)
    (a : Fin h → Fin r → ℤ) (n : Fin h → ℕ)
    (hne : (sol (K.localFlag hp N) a n).index ≠ 0) :
    (‖K.π‖⁻¹)^r * (μ (K.event a n)).toReal = ((sol (K.localFlag hp N) a n).index : ℝ)⁻¹ := by
  have he := pi_normal ν hv μ hμ
  let τ (u : Fin r → K.U) (y : Fin r → F) (j : Fin r) := K.val (u j) * y j
  have hτ (u) : MeasurePreserving (τ u) μ μ := by
    rw [he]
    exact measurePreserving_pi _ _ (f := fun j y => K.val (u j) * y) fun j => K.unit_pres ν hv _
  have inv (u : Fin r → K.U) (y) : τ u (τ (-u) y) = y := by
    funext j
    exact (show K.val (u j) * (K.val (-(u j)) * y j) = y j by
      rw [K.val_neg, mul_inv_cancel_left₀ (K.val_ne _)])
  have inj : Function.Injective (K.coords (r := r)) :=
    fun _ _ hxy => funext fun j => K.injective (congrFun hxy j)
  have hvb : μ (Set.range (K.coords (r := r))) = ENNReal.ofReal ‖K.π‖ ^ r := by
    rw [he, K.box_range, Measure.pi_pi]
    have h1 := K.level_vol ν hv 1
    rw [pow_one] at h1
    simp [h1]
  have hm := mass μ _ K.coords inj τ hτ (fun _ _ => rfl) inv
    (K.event_meas a n) (K.event_im hp N a n) (by rw [hvb]; finiteness) (Or.inl hne)
  rw [hvb, ENNReal.toReal_pow, ENNReal.toReal_ofReal K.pos.le] at hm
  have hi : ((sol (K.localFlag hp N) a n).index : ℝ) ≠ 0 := by exact_mod_cast hne
  rw [inv_pow, ← div_eq_inv_mul, div_eq_iff (pow_pos K.pos r).ne', hm, inv_mul_cancel_left₀ hi]

end Data
end Field


lemma ratio (hp : p.Prime) [NeZero (p^N)] (a : Fin h → Fin r → ℤ) (n : Fin h → ℕ)
    {d : ℕ} (hd : 0 < d) :
    ((sol (modular hp N d) a n).index : ℝ)⁻¹ =
    (((univ.filter fun x : Fin r → ZMod (p^N) =>
      ∀ i, (p : ZMod (p^N))^(N - digits p N d (n i)) *
        (∑ j, (a i j : ZMod (p^N)) * x j) = 0).card : ℝ) / (p : ℝ)^(N*r)) := by
  classical
  let H := sol (modular hp N d) a n
  have hcard : Nat.card H = (univ.filter fun x : Fin r → ZMod (p^N) =>
      ∀ i, (p : ZMod (p^N))^(N - digits p N d (n i)) *
        (∑ j, (a i j : ZMod (p^N)) * x j) = 0).card := by
    let S := univ.filter fun x : Fin r → ZMod (p^N) =>
      ∀ i, (p : ZMod (p^N))^(N - digits p N d (n i)) *
        (∑ j, (a i j : ZMod (p^N)) * x j) = 0
    have hset : (H : Set (Fin r → ZMod (p^N))) = (S : Set (Fin r → ZMod (p^N))) := by
      ext x
      change (∀ i, row (a i) x ∈ layer p N (max d 1) (n i)) ↔ x ∈ S
      simp only [max_eq_left (show 1 ≤ d from hd), layer_iff hp, S, mem_filter, mem_univ, true_and, row,
        AddMonoidHom.coe_mk, ZeroHom.coe_mk, zsmul_eq_mul]
    change Nat.card ↥(H : Set (Fin r → ZMod (p^N))) = S.card
    rw [hset, Nat.card_eq_fintype_card]
    exact Fintype.card_coe S
  have hmul := H.index_mul_card
  rw [Nat.card_pi] at hmul
  simp only [Nat.card_zmod, prod_const, card_univ, Fintype.card_fin, ← pow_mul] at hmul
  have eq : (H.index : ℝ) * (Nat.card H : ℝ) = (p : ℝ) ^ (N*r) := by exact_mod_cast hmul
  have hi : (H.index : ℝ) ≠ 0 := by exact_mod_cast H.index_ne_zero_of_finite
  have hpos : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  rw [← hcard, eq_div_iff (pow_pos hpos _).ne', ← eq, inv_mul_cancel_left₀ hi]


lemma main_index {F : Type} [NontriviallyNormedField F] [IsUltrametricDist F]
    [MeasurableSpace F] [BorelSpace F] (K : Data F) (ν : Measure F) [ν.IsAddHaarMeasure]
    (hv : Data.Normal ν) (hp : p.Prime) [CharP F p] (e : ℕ) (he : ‖K.π‖⁻¹ = (p:ℝ)^e)
    (a : Fin h → Fin r → ℤ) (n : Fin h → ℕ) (hn : ∀ i, 1 ≤ n i) (hu : ∀ i, n i ≤ N) :
    ((sol (K.localFlag hp N) a n).index : ℝ) =
      ∏ d ∈ good p N, ((sol (modular hp N d) a n).index : ℝ)^e := by
  apply law hp _ _ _ _ _ _ _ hn hu
  intro m hm hN
  change ((K.depth m).index : ℝ) = ∏ d ∈ good p N, ((layer p N (max d 1) m).index : ℝ)^e
  rw [K.depth_index ν hv m hm, he, ← digit_total hp m hm hN, ← Finset.prod_pow_eq_pow_sum]
  apply prod_congr rfl
  intro d hd
  rw [max_eq_left (show 1 ≤ d from good_pos hd), layer_index, Nat.cast_pow, ← pow_mul, ← pow_mul, mul_comm]

end AQ

open AQ

theorem Conjectures.EdgePublic.HcTorusCharacterJointCongruenceLaw : (by
  classical
  exact (∀ (F : Type) [NontriviallyNormedField F] [IsUltrametricDist F]
 [CompleteSpace F] [ProperSpace F] [SecondCountableTopology F]
 [MeasurableSpace F] [BorelSpace F] (π : F) (q : ℝ)
 (ν : MeasureTheory.Measure F) [ν.IsAddHaarMeasure],
 1 < q → ‖π‖ = q⁻¹ →
 (∀ x : F, x ≠ 0 → ∃ k : ℤ, ‖x‖ = ‖π‖ ^ k) →
 ν {x : F | ‖x‖ ≤ 1} = 1 →
 (∀ a : F, a ≠ 0 → ∀ S : Set F, MeasurableSet S →
   ν ((fun x => a*x) '' S) = ENNReal.ofReal ‖a‖ * ν S) →
∀ (p e : ℕ) [CharP F p] (hp : p.Prime), 0 < e → q = (p:ℝ)^e →
 ∀ (r h : ℕ), 0 < r → 0 < h →
 let E := Fin r → F
 letI : MeasurableSpace E := borel E
 letI : BorelSpace E := ⟨rfl⟩
 ∀ (μ : MeasureTheory.Measure E) [μ.IsAddHaarMeasure],
 μ {x : E | ∀ j, ‖x j‖ ≤ 1} = 1 →
 ∀ (a : Fin h → Fin r → ℤ) (n : Fin h → ℕ),
 (∀ i, ∃ j, a i j ≠ 0) → (∀ i, 1 ≤ n i) →
 let N := Finset.univ.sup n
 letI : NeZero (p^N) := ⟨pow_ne_zero N hp.ne_zero⟩
 let R := ZMod (p^N)
 let k := fun (d : ℕ) (i : Fin h) =>
   ∑ b ∈ Finset.range N, if d*p^b < n i then 1 else 0
 let ker := fun d => Finset.univ.filter (fun x : Fin r → R =>
   ∀ i, ((p:R)^(N-k d i))*(∑ j, (a i j:R)*x j) = 0)
 let χ := fun (i : Fin h) (t : E) => ∏ j, (t j)^(a i j)
 let event := {t : E | (∀ j, ‖t j-1‖ ≤ q⁻¹) ∧
   ∀ i, ‖χ i t-1‖ ≤ q^(-(n i:ℝ))}
 q^(r:ℝ)*(μ event).toReal =
 ∏ d ∈ Finset.range (N+1), if 0 < d ∧ ¬ p ∣ d then
   (((ker d).card:ℝ)/(p:ℝ)^(N*r))^e else 1)) := by
  classical
  intro F _ _ _ _ _ _ _ π q ν _ hq hπ hdisc hv hs p e _ hp _ he r h _ _
  dsimp only
  rw [← BorelSpace.measurable_eq (α := Fin r → F)]
  intro μ _ hμ a n _ hn
  let N := Finset.univ.sup n
  have : NeZero (p^N) := ⟨pow_ne_zero N hp.ne_zero⟩
  have hq0 : 0 < q := lt_trans zero_lt_one hq
  let K : AQ.Data F := ⟨π, by rw [hπ]; exact inv_pos.mpr hq0,
    by rw [hπ]; exact inv_lt_one_of_one_lt₀ hq, hdisc⟩
  have hν : AQ.Data.Normal ν := ⟨hv, hs⟩
  have hk : ‖K.π‖ = q⁻¹ := hπ
  have hk' : ‖K.π‖⁻¹ = q := by rw [hk, inv_inv]
  have hu (i) : n i ≤ N := Finset.le_sup (f := n) (mem_univ i)
  have hi := main_index K ν hν hp e (hk'.trans he) a n hn hu
  have nz : (sol (K.localFlag hp N) a n).index ≠ 0 := by
    have hpos : ((sol (K.localFlag hp N) a n).index : ℝ) ≠ 0 := by
      rw [hi]
      apply Finset.prod_ne_zero_iff.mpr
      intro d _
      apply pow_ne_zero
      exact_mod_cast (sol (modular hp N d) a n).index_ne_zero_of_finite
    exact_mod_cast hpos
  have hm := K.mass_event ν hν μ hμ hp N a n nz
  rw [hk', hi, ← Finset.prod_inv_distrib] at hm
  simp only [Real.rpow_neg hq0.le, Real.rpow_natCast, ← inv_pow]
  unfold AQ.Data.event at hm
  rw [hk] at hm
  refine hm.trans ?_
  rw [← Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro d hd
  rw [← inv_pow]
  exact congrArg (fun x : ℝ => x^e) (ratio hp a n (good_pos hd))

