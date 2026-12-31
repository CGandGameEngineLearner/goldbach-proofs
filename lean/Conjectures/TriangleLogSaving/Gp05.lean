import Mathlib

open Finset

namespace GP05

lemma residue {T : Finset ℕ} {q k : ℕ} (hq : 0 < q) (hk : q*k ≤ T.card) :
    ∃ a : ℕ, k ≤ (T.filter fun x => x % q = a).card := by
  obtain ⟨a, _, ha⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to
    (s := T) (t := range q) (n := k) (f := fun x => x % q)
    (fun x _ => mem_range.mpr (Nat.mod_lt x hq)) ⟨0, mem_range.mpr hq⟩
    (by simpa only [card_range] using hk)
  exact ⟨a, ha⟩

lemma spread {U : Finset ℕ} {n q : ℕ} (hq : 0 < q) (hu : U ⊆ range (n+1))
    (hc : n / (q*(q+1)) + 1 < U.card) :
    ∃ p : ℕ, q ≤ p ∧ p ≤ q+1 ∧ ∃ x ∈ U, ∃ y ∈ U, x % p ≠ y % p := by
  let m := q*(q+1)
  have hm : m ≠ 0 := (Nat.mul_pos hq (Nat.succ_pos q)).ne'
  have hlt : (range (n / m + 1)).card < U.card := by rwa [card_range]
  obtain ⟨x, hx, y, hy, hne, hdiv⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (f := fun x => x / m) hlt (by
      intro x hx
      exact mem_range.mpr (Nat.lt_succ_of_le
        (Nat.div_le_div (Nat.le_of_lt_succ (mem_range.mp (hu hx))) le_rfl hm)))
  by_cases hxq : x % q = y % q
  · refine ⟨q+1, Nat.le_succ q, le_rfl, x, hx, y, hy, ?_⟩
    intro hxq'
    have hp : Nat.Coprime q (q+1) := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right q)
    have hmod : x % m = y % m := (Nat.modEq_and_modEq_iff_modEq_mul hp).mp ⟨hxq, hxq'⟩
    apply hne
    calc
      x = x % m + m * (x / m) := (Nat.mod_add_div x m).symm
      _ = y % m + m * (y / m) := by rw [hmod, hdiv]
      _ = y := Nat.mod_add_div y m
  · exact ⟨q, le_rfl, Nat.le_succ q, x, hx, y, hy, hxq⟩

end GP05

noncomputable section
open Finset
namespace GP05

def ins (C : Finset ℕ) (z : ℤ) := if ∃ i ∈ C, z = (i:ℤ) then (1:ℝ) else 0

open scoped Classical in
def liftZ (C : Finset ℕ) := C.image (fun i => (i:ℤ))

def conv (C : Finset ℕ) (f : ℤ →₀ ℝ) (z : ℤ) := ∑ j ∈ C, f (z-(j:ℤ))

def rigid (C D : Finset ℕ) : Prop := ∀ X Y : ℤ →₀ ℝ,
  X.support ⊆ liftZ C → Y.support ⊆ liftZ D →
  (∀ z : ℤ, conv D X z = conv C Y z) →
  ∃ a : ℝ, ∀ z : ℤ, X z = a * ins C z ∧ Y z = a * ins D z

private lemma of_support {C : Finset ℕ} {f : ℤ →₀ ℝ} {z : ℤ}
    (hf : f.support ⊆ liftZ C) (hz : f z ≠ 0) : ∃ i ∈ C, z = (i : ℤ) := by
  obtain ⟨w, hw, rfl⟩ := mem_image.mp (hf (Finsupp.mem_support_iff.mpr hz))
  let _ : DecidableEq ℤ := fun a b => Classical.propDecidable (a = b)
  change w ∈ C.sup (fun i : ℕ => {(i : ℤ)}) at hw
  rw [sup_eq_biUnion, mem_biUnion] at hw
  simpa only [mem_singleton] using hw

private lemma extend_constant {C : Finset ℕ} {f : ℤ →₀ ℝ} {a : ℝ}
    (hf : f.support ⊆ liftZ C) (h : ∀ x ∈ C, f x = a) (z : ℤ) :
    f z = a * ins C z := by
  unfold ins
  split
  · next hz =>
    obtain ⟨x, hx, rfl⟩ := hz
    rw [mul_one, h x hx]
  · next hz =>
    rw [mul_zero]
    exact by_contra fun hn => hz (of_support hf hn)

private lemma ins_sum (C : Finset ℕ) (z : ℤ) :
    ins C z = ∑ i ∈ C, if z = (i:ℤ) then (1 : ℝ) else 0 := by
  unfold ins
  split
  · next hz =>
    obtain ⟨i, hi, rfl⟩ := hz
    rw [sum_eq_single_of_mem i hi]
    · simp
    · intro j _ hj
      exact ite_eq_right (by omega)
  · next hz =>
    exact (sum_eq_zero fun i hi => ite_eq_right fun h => hz ⟨i, hi, h⟩).symm

private lemma ins_comm (C D : Finset ℕ) (z : ℤ) :
    (∑ j ∈ D, ins C (z-j)) = ∑ i ∈ C, ins D (z-i) := by
  simp only [ins_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [show z - (j : ℤ) = (i : ℤ) ↔ z - (i : ℤ) = (j : ℤ) by omega]

/-- At the sums with the exceptional residue, the convolution equation has
    one term on each side. Positivity of the modulus is not needed for cancellation. -/
lemma rigid_of_sep {C D : Finset ℕ} {q a b u : ℕ} (_hq : 0 < q) (hC : C.Nonempty)
    (ha : ∀ x ∈ C, x % q = a) (hu : u ∈ D)
    (hb : ∀ x ∈ D, x ≠ u → x % q = b) (hne : u % q ≠ b) : rigid C D := by
  intro X Y hX hY hXY
  have uniq {x i j : ℕ} (hx : x ∈ C) (hi : i ∈ C) (hj : j ∈ D)
      (he : x+u=i+j) : u = j := by
    by_contra hj'
    have hm : x ≡ i [MOD q] := (ha _ hx).trans (ha _ hi).symm
    have ht : x + u ≡ i + j [MOD q] := he ▸ Nat.ModEq.refl _
    have h : u % q = j % q := Nat.ModEq.add_left_cancel hm ht
    exact hne (h.trans (hb _ hj (Ne.symm hj')))
  have constX (x : ℕ) (hx : x ∈ C) : X x = Y u := by
    have e := hXY ((x:ℤ) + u)
    unfold conv at e
    rw [sum_eq_single_of_mem u hu, sum_eq_single_of_mem x hx] at e
    · simpa only [add_sub_cancel_right, add_sub_cancel_left] using e
    · intro i hi hix
      by_contra hn
      obtain ⟨j, hj, he⟩ := of_support hY hn
      have h := uniq hx hi hj (by omega)
      omega
    · intro j hj hju
      by_contra hn
      obtain ⟨i, hi, he⟩ := of_support hX hn
      exact hju (uniq hx hi hj (by omega)).symm
  have ex := extend_constant hX constX
  have cancel (z : ℤ) :
      ∑ i ∈ C, (Y (z-i) - Y u * ins D (z-i)) = 0 := by
    rw [sum_sub_distrib, ← mul_sum, ← ins_comm, mul_sum, sub_eq_zero]
    exact (hXY z).symm.trans (sum_congr rfl fun _ _ => ex _)
  have constY (r : ℕ) (hr : r ∈ D) : Y r = Y u := by
    classical
    by_contra hr'
    let W := D.filter fun i : ℕ => Y i ≠ Y u
    have hw : W.Nonempty := ⟨r, mem_filter.mpr ⟨hr, hr'⟩⟩
    let v := W.min' hw
    have hv : v ∈ D ∧ Y v ≠ Y u := mem_filter.mp (W.min'_mem hw)
    let x := C.min' hC
    have hx : x ∈ C := C.min'_mem hC
    have e := cancel ((x:ℤ) + v)
    rw [sum_eq_single_of_mem x hx] at e
    · rw [add_sub_cancel_left, ins, ite_eq_left (show ∃ i ∈ D, (v:ℤ) = (i:ℤ) from
        ⟨v, hv.1, rfl⟩), mul_one, sub_eq_zero] at e
      exact hv.2 e
    · intro i hi hix
      have hxi : x ≤ i := C.min'_le i hi
      rw [sub_eq_zero, ins]
      split
      · next hj =>
        rw [mul_one]
        obtain ⟨j,hj,he⟩ := hj
        rw [he]
        by_contra hn
        have hvj : v ≤ j := W.min'_le j (mem_filter.mpr ⟨hj, hn⟩)
        omega
      · next hj =>
        rw [mul_zero]
        exact by_contra fun hn => hj (of_support hY hn)
  exact ⟨Y u, fun z => ⟨ex z, extend_constant hY constY z⟩⟩

end GP05
end

open Finset Filter Real
namespace GP05

/-- Choose a modulus of order log n and a subtable size of order n/(log n)^3.
The product of the two trial moduli is large enough to force separation. -/
lemma scales {c : ℝ} (hc : 0 < c) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ n : ℕ in atTop,
      let L := log n
      let Z := (n : ℝ) / L^2
      ∃ q h : ℕ, 0 < q ∧ 0 < h ∧ b*Z ≤ h*L ∧
        (↑((q+1)*(3*h)) : ℝ) ≤ c*Z ∧ (↑(n/(q*(q+1))+1) : ℝ) < c*Z := by
  let A : ℝ := 1 + 4/c
  have ha : 1 ≤ A := le_add_of_nonneg_right (by positivity)
  have hap : 0 < A := zero_lt_one.trans_le ha
  have hca : 4 ≤ c*A := by
    dsimp [A]
    rw [mul_add, mul_one, mul_div_cancel₀ _ hc.ne']
    linarith
  let b := c / (6 * (A+2))
  have hb : 0 < b := by unfold b; positivity
  have hbc : 6 * (A+2) * b = c := mul_div_cancel₀ _ (by positivity)
  refine ⟨b,hb,?_⟩
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [(Real.tendsto_log_atTop.comp hn).eventually (eventually_ge_atTop 1),
    hn.eventually ((Real.isLittleO_pow_log_id_atTop (n := 3)).bound hb)] with n hlog hpow
  let L := log (n:ℝ)
  let Z := (n:ℝ) / L^2
  change 1 ≤ L at hlog
  have hl : 0 < L := zero_lt_one.trans_le hlog
  have hp : L^3 ≤ b * (n:ℝ) := by
    change ‖L^3‖ ≤ b * ‖(n:ℝ)‖ at hpow
    simpa only [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hl.le 3),
      abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n)] using hpow
  have hZ : Z * L^2 = (n:ℝ) := div_mul_cancel₀ _ (by positivity)
  have hbz : L ≤ b*Z := by
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos hl)
    rw [mul_assoc b, hZ]
    exact (show L * L^2 = L^3 by ring).le.trans hp
  let q := ⌈A * L⌉₊
  let h := ⌈b * Z / L⌉₊
  have hq : 0 < q := Nat.ceil_pos.mpr (by positivity)
  have hh : 0 < h := Nat.ceil_pos.mpr (div_pos (hl.trans_le hbz) hl)
  have hqlo : A * L ≤ q := Nat.le_ceil _
  have hqhi : (q:ℝ)+1 ≤ (A+2) * L := by
    have hq' : (q:ℝ) < A*L+1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have hhhi : (h:ℝ)*L ≤ 2*(b*Z) := by
    have hh' : (h:ℝ) < b*Z/L+1 :=
      Nat.ceil_lt_add_one (div_nonneg (hl.le.trans hbz) hl.le)
    have hx := mul_lt_mul_of_pos_right hh' hl
    rw [add_mul, div_mul_cancel₀ _ hl.ne'] at hx
    linarith
  have hcap : (↑((q+1)*(3*h)) : ℝ) ≤ c*Z := by
    push_cast
    calc
      _ ≤ ((A+2)*L) * (3*h) := mul_le_mul_of_nonneg_right hqhi (by positivity)
      _ = 3*(A+2) * ((h:ℝ)*L) := by ring
      _ ≤ 3*(A+2) * (2*(b*Z)) := mul_le_mul_of_nonneg_left hhhi (by positivity)
      _ = (6*(A+2)*b)*Z := by ring
      _ = _ := by rw [hbc]
  refine ⟨q, h, hq, hh, (div_le_iff₀ hl).mp (Nat.le_ceil _), hcap, ?_⟩
  have hbig : (6:ℝ) ≤ c*Z := by
    have : 6 ≤ (q+1)*(3*h) := by nlinarith
    exact (show (6:ℝ) ≤ ↑((q+1)*(3*h)) by exact_mod_cast this).trans hcap
  have hmul : 4 * L^2 ≤ c * (↑(q*(q+1)) : ℝ) := by
    push_cast
    have hql : L ≤ (q:ℝ) :=
      (le_mul_of_one_le_left hl.le ha).trans hqlo
    calc
      _ ≤ (c*A)*L^2 := mul_le_mul_of_nonneg_right hca (sq_nonneg _)
      _ = c * (A*L*L) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul hqlo (by linarith) hl.le (by positivity)) hc.le
  have hdiv : (n:ℝ) / (↑(q*(q+1)) : ℝ) ≤ c*Z / 4 := by
    apply (div_le_iff₀ (by positivity)).mpr
    have hz : 0 ≤ Z := by unfold Z; positivity
    have := mul_le_mul_of_nonneg_left hmul hz
    linarith only [this,hZ]
  rw [Nat.cast_add, Nat.cast_one]
  have hv : (↑(n/(q*(q+1))) : ℝ) ≤ c*Z / 4 := Nat.cast_div_le.trans hdiv
  linarith only [hv, hbig]

end GP05

namespace GP05

/-- Only the size assumptions and the interval bound on U are needed here.
Both U-subtables use the same exceptional element and the same main residue. -/
lemma select_tables {n q h : ℕ} {T U G : Finset ℕ}
    (hq : 0 < q) (hh : 0 < h) (hu : U ⊆ range (n+1))
    (hsep : n / (q*(q+1)) + 1 < U.card)
    (ht : (q+1)*(3*h) ≤ T.card) (hw : (q+1)*(3*h) ≤ U.card)
    (hg : (q+1)*(3*h) ≤ G.card) :
    ∃ C D F Y V : Finset ℕ,
      C ⊆ T ∧ D ⊆ F ∧ F ⊆ U ∧ Y ⊆ V ∧ V ⊆ G ∧
      C.card = h ∧ D.card = 2*h ∧ F.card = 3*h ∧ Y.card = 2*h ∧ V.card = 3*h ∧
      rigid C D ∧ rigid C F ∧
      10*(C.card+D.card) ≤ 30*C.card+(C ∪ D ∪ V).card ∧
      30*C.card+(C ∪ F ∪ Y).card < 10*(C.card+F.card) := by
  obtain ⟨p,hp,hpq,x,hx,y,hy,hxy⟩ := spread hq hu hsep
  have hp0 := hq.trans_le hp
  have hmul : p*(3*h) ≤ (q+1)*(3*h) := Nat.mul_le_mul_right _ hpq
  obtain ⟨a,ha⟩ := residue hp0 (hmul.trans ht)
  obtain ⟨b,hb⟩ := residue hp0 (hmul.trans hw)
  obtain ⟨u,huU,hne⟩ : ∃ u ∈ U, u % p ≠ b := by
    by_cases e : x % p = b
    · exact ⟨y,hy,fun f => hxy (e.trans f.symm)⟩
    · exact ⟨x,hx,e⟩
  obtain ⟨C,hCa,hC⟩ := exists_subset_card_eq ((show h ≤ 3*h by omega).trans ha)
  have hc : C.Nonempty := card_pos.mp (by omega)
  have hCa' : ∀ v ∈ C, v % p = a := fun v hv => (mem_filter.mp (hCa hv)).2
  obtain ⟨F,hFb,hF⟩ := exists_subset_card_eq ((Nat.sub_le (3*h) 1).trans hb)
  obtain ⟨D,hDF,hD⟩ := exists_subset_card_eq (show 2*h-1 ≤ F.card by omega)
  have hFu : u ∉ F := fun e => hne (mem_filter.mp (hFb e)).2
  have hDu : u ∉ D := fun e => hFu (hDF e)
  have hDF' : insert u D ⊆ insert u F := insert_subset_insert u hDF
  have hFU : insert u F ⊆ U :=
    insert_subset huU (hFb.trans (filter_subset _ _))
  have hmain : ∀ v ∈ insert u F, v ≠ u → v % p = b := by
    intro v hv he
    exact (mem_filter.mp (hFb ((mem_insert.mp hv).resolve_left he))).2
  have hFc : (insert u F).card = 3*h := by rw [card_insert_of_notMem hFu]; omega
  have hDc : (insert u D).card = 2*h := by rw [card_insert_of_notMem hDu]; omega
  have hG : 3*h ≤ G.card := (Nat.le_mul_of_pos_left _ (Nat.succ_pos q)).trans hg
  obtain ⟨V,hVG,hV⟩ := exists_subset_card_eq hG
  obtain ⟨Y,hYV,hY⟩ := exists_subset_card_eq (show 2*h ≤ V.card by omega)
  refine ⟨C,insert u D,insert u F,Y,V,hCa.trans (filter_subset _ _),hDF',hFU,hYV,hVG,
    hC,hDc,hFc,hY,hV,?_,?_,?_,?_⟩
  · exact rigid_of_sep hp0 hc hCa' (mem_insert_self _ _)
      (fun v hv => hmain v (hDF' hv)) hne
  · exact rigid_of_sep hp0 hc hCa' (mem_insert_self _ _) hmain hne
  · omega
  · have h₁ := card_union_le C (insert u F)
    have h₂ := card_union_le (C ∪ insert u F) Y
    omega

end GP05


theorem Conjectures.TriangleLogSaving.Gp05 : (open scoped Classical in
∀ c : ℝ, 0 < c → ∃ b : ℝ, 0 < b ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 1024 ≤ n → Even n →
let L := Real.log n
let Z := (n:ℝ)/L^2
let I := (Finset.Icc 1 n).filter fun x => n ≤ 4*x ∧ 2*x < n
let A := I.filter Nat.Prime
let B := I.filter fun x => (n-x).Prime
let R := B.filter fun x => n < x.minFac^3
let G := R ∩ A
let T := (R \ G).filter fun x => x.minFac^5 ≤ n^2
let U := ((R \ G) \ T).filter fun x => 4*x.minFac^2 ≤ n
let ins := fun (C : Finset ℕ) (z : ℤ) => if ∃ i ∈ C, z = (i:ℤ) then (1:ℝ) else 0
let liftZ := fun C : Finset ℕ => C.image (fun i => (i:ℤ))
let mul := fun (C : Finset ℕ) (f : ℤ →₀ ℝ) (z : ℤ) => ∑ j ∈ C, f (z-(j:ℤ))
let rigid := fun (C D : Finset ℕ) => ∀ X Y : ℤ →₀ ℝ,
 X.support ⊆ liftZ C → Y.support ⊆ liftZ D →
 (∀ z : ℤ, mul D X z = mul C Y z) →
 ∃ a : ℝ, ∀ z : ℤ, X z = a * ins C z ∧ Y z = a * ins D z
c*Z ≤ T.card → c*Z ≤ U.card → c*Z ≤ G.card →
∃ h : ℕ, b*Z ≤ h*L ∧ ∃ C D F Y V : Finset ℕ,
 C ⊆ T ∧ D ⊆ F ∧ F ⊆ U ∧ Y ⊆ V ∧ V ⊆ G ∧
 C.card = h ∧ D.card = 2*h ∧ F.card = 3*h ∧ Y.card = 2*h ∧ V.card = 3*h ∧
 rigid C D ∧ rigid C F ∧
 10*(C.card+D.card) ≤ 30*C.card+(C ∪ D ∪ V).card ∧
 30*C.card+(C ∪ F ∪ Y).card < 10*(C.card+F.card)) := by
  intro c hc
  obtain ⟨b,hb,he⟩ := GP05.scales hc
  obtain ⟨n₀,hn₀⟩ := eventually_atTop.mp he
  refine ⟨b,hb,n₀,fun n hn _ _ => ?_⟩
  intro L Z I A B R G T U ins liftZ mul rigid ht hu hg
  obtain ⟨q,h,hq,hh,hlo,hcap,hsep⟩ := hn₀ n hn
  have hr : U ⊆ Finset.range (n+1) := by
    intro x hx
    have hxR : x ∈ R := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (mem_filter.mp hx).1).1).1
    have hxI : x ∈ I := (mem_filter.mp (mem_filter.mp hxR).1).1
    exact mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp (mem_filter.mp hxI).1).2)
  exact ⟨h, hlo, GP05.select_tables hq hh hr (Nat.cast_lt.mp (hsep.trans_le hu))
    (Nat.cast_le.mp (hcap.trans ht)) (Nat.cast_le.mp (hcap.trans hu))
    (Nat.cast_le.mp (hcap.trans hg))⟩
