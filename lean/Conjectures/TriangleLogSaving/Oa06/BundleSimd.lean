import Conjectures.TriangleLogSaving.Oa06.Scene

namespace OA06Proof

open OA04Proof Finset

def v4Add (a b : V4Z) : V4Z :=
  (a.1 + b.1, a.2.1 + b.2.1, a.2.2.1 + b.2.2.1, a.2.2.2 + b.2.2.2)

def bZ1 (t i : ℕ) (u : Bool) : V4Z :=
  if u then v4Add (pZ1 t i) (pZ1 t (owner i)) else pZ1 t i

def bZ2 (t i : ℕ) (u : Bool) : V4Z :=
  if u then v4Add (pZ2 t i) (pZ2 t (owner i)) else pZ2 t i

def bundle (i : ℕ) (u : Bool) : Finset ℕ :=
  if u then {i, owner i} else {i}

def bundleBit (i : ℕ) (u : Bool) : ℕ :=
  if u then bitS i ||| bitS (owner i) else bitS i

def bundleZeroMask (t i : ℕ) (u : Bool) : ℕ :=
  if u then om (owner i) ^^^ tabMask t i else 0

def e0Z : V4Z := (1, 0, 0, 0)
def e1Z : V4Z := (0, 1, 0, 0)
def e2Z : V4Z := (0, 0, 1, 0)
def e3Z : V4Z := (0, 0, 0, 1)

lemma boundV4_e0 : boundV4 e0Z := by simp [boundV4, e0Z]
lemma boundV4_e1 : boundV4 e1Z := by simp [boundV4, e1Z]
lemma boundV4_e2 : boundV4 e2Z := by simp [boundV4, e2Z]
lemma boundV4_e3 : boundV4 e3Z := by simp [boundV4, e3Z]

def checkBoundBundle (t : ℕ) : Bool :=
  (List.range 179).all fun i =>
    boundV4B (pZ1 t i) && boundV4B (pZ2 t i) &&
    (if i < 28 then true else boundV4B (bZ1 t i true) && boundV4B (bZ2 t i true))

lemma boundBundle_spec {t : ℕ} (h : checkBoundBundle t = true) :
    (∀ i < 179, boundV4 (pZ1 t i) ∧ boundV4 (pZ2 t i)) ∧
    (∀ i < 179, ∀ u : Bool, (u = true → 28 ≤ i) → boundV4 (bZ1 t i u) ∧ boundV4 (bZ2 t i u)) := by
  have hall := List.all_eq_true.mp h
  have h1 : ∀ i < 179, boundV4 (pZ1 t i) ∧ boundV4 (pZ2 t i) := by
    intro i hi
    have hhi := hall i (List.mem_range.mpr hi)
    simp only [Bool.and_eq_true] at hhi
    exact ⟨boundV4_of_bool hhi.1.1, boundV4_of_bool hhi.1.2⟩
  refine ⟨h1, fun i hi u hu => ?_⟩
  cases u with
  | false => exact h1 i hi
  | true =>
    have h28 : 28 ≤ i := hu rfl
    have hhi := hall i (List.mem_range.mpr hi)
    have hlt : ¬ i < 28 := by omega
    simp only [hlt, ↓reduceIte, Bool.and_eq_true] at hhi
    exact ⟨boundV4_of_bool hhi.2.1, boundV4_of_bool hhi.2.2⟩

def checkNoSubNonPar (t : ℕ) : Bool :=
  (List.range 179).all fun i =>
    if i < 28 then true
    else (List.range 179).all fun j =>
      if j ≤ i then true
      else (owner i != owner j) || ((tabMask t i &&& tabMask t j) == 0)



lemma owner_of_touch_lt {t i j : ℕ} (hns : checkNoSubNonPar t = true)
    (hi : i < 179) (hj : j < 179) (hlt : i < j)
    (ho : owner i = owner j) (ht : (tabMask t i &&& tabMask t j) ≠ 0) :
    i = owner j ∧ 28 ≤ j := by
  have hi28 : i < 28 := by
    by_contra hge
    have h1 := List.all_eq_true.mp hns i (List.mem_range.mpr hi)
    simp only [hge, ↓reduceIte] at h1
    have h2 := List.all_eq_true.mp h1 j (List.mem_range.mpr hj)
    have hle : ¬ j ≤ i := by omega
    simp only [hle, ↓reduceIte, Bool.or_eq_true, bne_iff_ne, beq_iff_eq] at h2
    rcases h2 with hne | hz
    · exact hne ho
    · exact ht hz
  have hoi : owner i = i := (parent_owner_ok ⟨i, hi28⟩).1
  have hioj : i = owner j := hoi.symm.trans ho
  have hj28 : 28 ≤ j := by
    by_contra hjlt
    have hoj : owner j = j := (parent_owner_ok ⟨j, by omega⟩).1
    omega
  exact ⟨hioj, hj28⟩

lemma bundle_sub_I {i : ℕ} (hi : i < 179) (u : Bool) : bundle i u ⊆ I := by
  have holt : owner i < 28 := owner_lt ⟨i, hi⟩
  cases u with
  | false => simp [bundle, I, hi]
  | true => simp [bundle, I, insert_subset_iff, hi, show owner i < 179 by omega]

lemma bundle_owner {i r : ℕ} (hi : i < 179) {u : Bool} (hr : r ∈ bundle i u) :
    owner r = owner i := by
  cases u with
  | false => simp only [bundle, Bool.false_eq_true, ↓reduceIte, mem_singleton] at hr; rw [hr]
  | true =>
    simp only [bundle, ↓reduceIte, mem_insert, mem_singleton] at hr
    rcases hr with rfl | rfl
    · rfl
    · exact (parent_owner_ok ⟨owner i, owner_lt ⟨i, hi⟩⟩).1

lemma bundle_disjoint {i j : ℕ} (hi : i < 179) (hj : j < 179)
    (hne : owner i ≠ owner j) (ui uj : Bool) :
    Disjoint (bundle i ui) (bundle j uj) :=
  disjoint_left.mpr fun _ hri hrj => hne ((bundle_owner hi hri).symm.trans (bundle_owner hj hrj))

lemma bundleBit_false {i r : ℕ} {u : Bool} (hr : r ∉ bundle i u) :
    (bundleBit i u).testBit (posS r) = false := by
  have inj : Function.Injective posS := fun x y h => by unfold posS at h; omega
  cases u with
  | false =>
    simp only [bundle, Bool.false_eq_true, ↓reduceIte, mem_singleton] at hr
    simp only [bundleBit, Bool.false_eq_true, ↓reduceIte, bitS, Nat.testBit_two_pow,
      inj.eq_iff, decide_eq_false_iff_not]
    exact Ne.symm hr
  | true =>
    simp only [bundle, ↓reduceIte, mem_insert, mem_singleton, not_or] at hr
    simp only [bundleBit, ↓reduceIte, bitS, Nat.testBit_or, Nat.testBit_two_pow,
      inj.eq_iff, Bool.or_eq_false_iff, decide_eq_false_iff_not]
    exact ⟨Ne.symm hr.1, Ne.symm hr.2⟩

lemma bsum_v4 (t : Fin 64) {d : ℕ → ℝ} {i : ℕ} (hi : i < 179) {u : Bool}
    (hu : u = true → 28 ≤ i ∧ linOf (tabOf (tableOfIdx t) (owner i)) d = linOf (tabOf (tableOfIdx t) i) d)
    (g : ℕ → V4Z) (m : Fin 4) :
    ∑ r ∈ bundle i u, (coordZ (g r) m : ℝ) * linOf (tabOf (tableOfIdx t) r) d =
    (coordZ (if u then v4Add (g i) (g (owner i)) else g i) m : ℝ) * linOf (tabOf (tableOfIdx t) i) d := by
  cases u with
  | false => simp [bundle]
  | true =>
    obtain ⟨h28, heq⟩ := hu rfl
    have holt : owner i < 28 := owner_lt ⟨i, hi⟩
    have hne : i ≠ owner i := by omega
    simp only [bundle, ↓reduceIte, Finset.sum_pair hne, heq]
    fin_cases m <;> simp only [coordZ, v4Add, Int.cast_add] <;> ring

-- Zero-certificate engine
def colTab (t x : ℕ) : List ℕ :=
  (List.range 179).filter fun r => (tabMask t r).testBit x

def colsTab (t : ℕ) : List (List ℕ) :=
  (List.range 171).map (colTab t)

lemma colsTab_getD (t x : ℕ) (hx : x < 171) : (colsTab t).getD x [] = colTab t x := by
  simp [colsTab, List.getD_eq_getElem?_getD, hx]

lemma foldl_add_int (L : List ℕ) (f : ℕ → ℤ) (acc : ℤ) :
    L.foldl (fun a r => a + f r) acc = acc + (L.map f).sum := by
  induction L generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
    ring

lemma list_map_sum_eq_finset {L : List ℕ} (hnd : L.Nodup) (f : ℕ → ℤ) :
    (L.map f).sum = ∑ r ∈ L.toFinset, f r := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.sum_cons, List.toFinset_cons,
      Finset.sum_insert (by simpa using hnd.1), ih hnd.2]

def checkCertCols (cols : List (List ℕ)) (zmask : ℕ) (totC : ℤ) (cPack : ℕ) : Bool :=
  ((List.range 179).foldl (fun acc r => acc + getS24 cPack r) 0 == totC) &&
  (List.range 171).all fun x =>
    zmask.testBit x ||
    (totC - 2 * (cols.getD x []).foldl (fun acc r => acc + getS24 cPack r) 0 == 0)

lemma zeroCert_sum_zero (t : Fin 64) {d : ℕ → ℝ} {zmask : ℕ}
    (hz : ∀ x < 171, zmask.testBit x = true → d x = 0)
    {totC : ℤ} {cPack : ℕ}
    (hchk : checkCertCols (colsTab t.val) zmask totC cPack = true) :
    ∑ r ∈ I, (getS24 cPack r : ℝ) * linOf (tabOf (tableOfIdx t) r) d = 0 := by
  obtain ⟨htotB, hallx⟩ := Bool.and_eq_true_iff.mp hchk
  set c : ℕ → ℤ := fun r => getS24 cPack r
  have htot : ∑ r ∈ I, c r = totC := by
    have h1 := beq_iff_eq.mp htotB
    rw [foldl_add_int, zero_add, list_map_sum_eq_finset List.nodup_range] at h1
    simpa [I, List.toFinset_range] using h1
  have hswap : ∑ r ∈ I, (c r : ℝ) * linOf (tabOf (tableOfIdx t) r) d =
      ∑ x ∈ D, (∑ r ∈ I, (if x ∈ tabOf (tableOfIdx t) r then -(c r : ℝ) else (c r : ℝ))) * d x := by
    simp_rw [linOf, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    split_ifs <;> ring
  rw [hswap]
  refine Finset.sum_eq_zero fun x hxD => ?_
  have hx : x < 171 := mem_range.mp hxD
  have hbx := List.all_eq_true.mp hallx x (List.mem_range.mpr hx)
  rcases Bool.or_eq_true_iff.mp hbx with hzm | hcol0
  · rw [hz x hx hzm, mul_zero]
  · have hcol_eq : (∑ r ∈ I.filter (fun r => x ∈ tabOf (tableOfIdx t) r), c r) =
        ((colsTab t.val).getD x []).foldl (fun acc r => acc + c r) 0 := by
      rw [colsTab_getD t.val x hx, foldl_add_int, zero_add,
        list_map_sum_eq_finset (L := colTab t.val x) (List.nodup_range.filter _)]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext r
      simp only [colTab, List.mem_toFinset, List.mem_filter, List.mem_range, Finset.mem_filter, Finset.mem_range, I]
      exact and_congr_right fun hr => (tabMask_testBit_iff t hr x).symm
    have hcoeff : ∑ r ∈ I, (if x ∈ tabOf (tableOfIdx t) r then -(c r : ℝ) else (c r : ℝ)) =
        ((totC - 2 * ((colsTab t.val).getD x []).foldl (fun acc r => acc + c r) 0 : ℤ) : ℝ) := by
      have he (r : ℕ) : (if x ∈ tabOf (tableOfIdx t) r then -(c r : ℝ) else (c r : ℝ)) =
          (c r : ℝ) - 2 * (if x ∈ tabOf (tableOfIdx t) r then (c r : ℝ) else 0) := by
        split_ifs <;> ring
      simp_rw [he]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite, Finset.sum_const_zero, add_zero]
      rw [← hcol_eq, ← htot]
      push_cast
      rfl
    rw [hcoeff, beq_iff_eq.mp hcol0, Int.cast_zero, zero_mul]

lemma zero_of_bundleZeroMask {t : Fin 64} {e : ℕ} {m d : ℕ → ℝ} (h : Scene t e m d)
    {i : ℕ} (hiA : i ∈ active t e d) {u : Bool}
    (hu : u = true → 28 ≤ i ∧ owner i ∈ active t e d)
    {x : ℕ} (hbit : (bundleZeroMask t.val i u).testBit x = true) : d x = 0 := by
  cases u with
  | false => simp [bundleZeroMask] at hbit
  | true =>
    have hi : i < 179 := mem_range.mp (act_in t e d hiA)
    have hgp := (tabGeom_props t).1 ⟨i, hi⟩
    simp only [bundleZeroMask, ↓reduceIte, Nat.testBit_xor] at hbit
    have hti_false : (tabMask t.val i).testBit x = false := by
      by_contra hti
      have hti' : (tabMask t.val i).testBit x = true := Bool.eq_true_of_not_eq_false hti
      have ho_true : (om (owner i)).testBit x = true := by
        have h1 := congrArg (fun n : ℕ => n.testBit x) hgp.1
        rw [Nat.testBit_and, hti', Bool.true_and] at h1
        exact h1
      rw [ho_true, hti'] at hbit
      simp at hbit
    have ho_true : (om (owner i)).testBit x = true := by
      rw [hti_false] at hbit
      simpa using hbit
    have hx_o : x ∈ tabOf (tableOfIdx t) (owner i) :=
      (om_testBit_iff_tab t (parent_isFix (owner_lt ⟨i, hi⟩)) x).mp ho_true
    have hx_ni : x ∉ tabOf (tableOfIdx t) i := by
      intro hmem
      have := (tabMask_testBit_iff t hi x).mpr hmem
      rw [hti_false] at this
      cases this
    exact zero_on_sdiff h (tab_sub_owner t hi) (tabOfIdx_sub_D t (owner i))
      (h.bal i hiA) (h.bal (owner i) (hu rfl).2) hx_o hx_ni

structure Cert2 where
  a : ℕ
  ua : Bool
  b : ℕ
  ub : Bool
  e : ℕ
  tidx : ℕ
  totC : ℤ
  cPack : ℕ

structure Cert3 where
  a : ℕ
  ua : Bool
  b : ℕ
  ub : Bool
  c : ℕ
  uc : Bool
  e : ℕ
  tidx : ℕ
  totC : ℤ
  cPack : ℕ

def bcoeff (cPack i : ℕ) (u : Bool) : ℤ :=
  if u then getS24 cPack i + getS24 cPack (owner i) else getS24 cPack i

def checkCert2 (t : ℕ) (cols : List (List ℕ)) (ct : Cert2) : Bool :=
  let zmask := bundleZeroMask t ct.a ct.ua ||| bundleZeroMask t ct.b ct.ub
  let ka := bcoeff ct.cPack ct.a ct.ua
  let kb := bcoeff ct.cPack ct.b ct.ub
  (getS24 ct.cPack ct.e == 0) &&
  (if ct.tidx == 0 then (ka != 0 && kb == 0) else (ka == 0 && kb != 0)) &&
  checkCertCols cols zmask ct.totC ct.cPack

def checkCert3 (t : ℕ) (cols : List (List ℕ)) (ct : Cert3) : Bool :=
  let zmask := bundleZeroMask t ct.a ct.ua ||| bundleZeroMask t ct.b ct.ub ||| bundleZeroMask t ct.c ct.uc
  let ka := bcoeff ct.cPack ct.a ct.ua
  let kb := bcoeff ct.cPack ct.b ct.ub
  let kc := bcoeff ct.cPack ct.c ct.uc
  (getS24 ct.cPack ct.e == 0) &&
  (if ct.tidx == 0 then (ka != 0 && kb == 0 && kc == 0)
   else if ct.tidx == 1 then (ka == 0 && kb != 0 && kc == 0)
   else (ka == 0 && kb == 0 && kc != 0)) &&
  checkCertCols cols zmask ct.totC ct.cPack

lemma bsum_scalar (t : Fin 64) {d : ℕ → ℝ} {cPack i : ℕ} (hi : i < 179) {u : Bool}
    (hu : u = true → 28 ≤ i ∧ linOf (tabOf (tableOfIdx t) (owner i)) d = linOf (tabOf (tableOfIdx t) i) d) :
    ∑ r ∈ bundle i u, (getS24 cPack r : ℝ) * linOf (tabOf (tableOfIdx t) r) d =
    (bcoeff cPack i u : ℝ) * linOf (tabOf (tableOfIdx t) i) d := by
  cases u with
  | false => simp [bundle, bcoeff]
  | true =>
    obtain ⟨h28, heq⟩ := hu rfl
    have holt : owner i < 28 := owner_lt ⟨i, hi⟩
    have hne : i ≠ owner i := by omega
    simp only [bundle, bcoeff, ↓reduceIte, Finset.sum_pair hne, heq, Int.cast_add]
    ring

lemma cert2_contra {t : Fin 64} {e : ℕ} {m d : ℕ → ℝ} (h : Scene t e m d)
    {a b : ℕ} {ua ub : Bool}
    (haA : a ∈ active t e d) (hbA : b ∈ active t e d)
    (ho : owner a ≠ owner b)
    (hua : ua = true → 28 ≤ a ∧ owner a ∈ active t e d)
    (hub : ub = true → 28 ≤ b ∧ owner b ∈ active t e d)
    (hcov : active t e d = bundle a ua ∪ bundle b ub)
    {ct : Cert2} (hma : ct.a = a) (hmua : ct.ua = ua) (hmb : ct.b = b) (hmub : ct.ub = ub) (hme : ct.e = e)
    (hchk : checkCert2 t.val (colsTab t.val) ct = true) : False := by
  subst hma hmua hmb hmub hme
  simp only [checkCert2, Bool.and_eq_true] at hchk
  obtain ⟨⟨hce0, hks⟩, hcols⟩ := hchk
  have haI : ct.a < 179 := mem_range.mp (act_in t ct.e d haA)
  have hbI : ct.b < 179 := mem_range.mp (act_in t ct.e d hbA)
  have hz : ∀ x < 171, (bundleZeroMask t.val ct.a ct.ua ||| bundleZeroMask t.val ct.b ct.ub).testBit x = true → d x = 0 := by
    intro x _ hbit
    rw [Nat.testBit_or, Bool.or_eq_true] at hbit
    rcases hbit with h1 | h2
    · exact zero_of_bundleZeroMask h haA hua h1
    · exact zero_of_bundleZeroMask h hbA hub h2
  have hsum0 := zeroCert_sum_zero t hz hcols
  have hsub : active t ct.e d ⊆ I := act_in t ct.e d
  have hred : ∑ r ∈ active t ct.e d, (getS24 ct.cPack r : ℝ) * linOf (tabOf (tableOfIdx t) r) d = 0 := by
    rw [← hsum0]
    refine Finset.sum_subset hsub fun r hrI hrn => ?_
    by_cases hre : r = ct.e
    · subst hre; rw [beq_iff_eq.mp hce0, Int.cast_zero, zero_mul]
    · have h0 : linOf (tabOf (tableOfIdx t) r) d = 0 := by
        by_contra hnz
        exact hrn (mem_filter.mpr ⟨mem_erase.mpr ⟨hre, hrI⟩, hnz⟩)
      rw [h0, mul_zero]
  rw [hcov, Finset.sum_union (bundle_disjoint haI hbI ho ct.ua ct.ub)] at hred
  have hta : ct.ua = true → 28 ≤ ct.a ∧ linOf (tabOf (tableOfIdx t) (owner ct.a)) d = linOf (tabOf (tableOfIdx t) ct.a) d :=
    fun hu => ⟨(hua hu).1, tied_sub h (tab_sub_owner t haI) (h.bal ct.a haA) (h.bal (owner ct.a) (hua hu).2)⟩
  have htb : ct.ub = true → 28 ≤ ct.b ∧ linOf (tabOf (tableOfIdx t) (owner ct.b)) d = linOf (tabOf (tableOfIdx t) ct.b) d :=
    fun hu => ⟨(hub hu).1, tied_sub h (tab_sub_owner t hbI) (h.bal ct.b hbA) (h.bal (owner ct.b) (hub hu).2)⟩
  rw [bsum_scalar t haI hta, bsum_scalar t hbI htb] at hred
  have hna : linOf (tabOf (tableOfIdx t) ct.a) d ≠ 0 := (mem_filter.mp haA).2
  have hnb : linOf (tabOf (tableOfIdx t) ct.b) d ≠ 0 := (mem_filter.mp hbA).2
  split_ifs at hks
  · obtain ⟨hka, hkb⟩ := Bool.and_eq_true_iff.mp hks
    rw [beq_iff_eq.mp hkb, Int.cast_zero, zero_mul, add_zero] at hred
    exact hna ((mul_eq_zero.mp hred).resolve_left (by exact_mod_cast bne_iff_ne.mp hka))
  · obtain ⟨hka, hkb⟩ := Bool.and_eq_true_iff.mp hks
    rw [beq_iff_eq.mp hka, Int.cast_zero, zero_mul, zero_add] at hred
    exact hnb ((mul_eq_zero.mp hred).resolve_left (by exact_mod_cast bne_iff_ne.mp hkb))

lemma cert3_contra {t : Fin 64} {e : ℕ} {m d : ℕ → ℝ} (h : Scene t e m d)
    {a b c : ℕ} {ua ub uc : Bool}
    (haA : a ∈ active t e d) (hbA : b ∈ active t e d) (hcA : c ∈ active t e d)
    (hoab : owner a ≠ owner b) (hoac : owner a ≠ owner c) (hobc : owner b ≠ owner c)
    (hua : ua = true → 28 ≤ a ∧ owner a ∈ active t e d)
    (hub : ub = true → 28 ≤ b ∧ owner b ∈ active t e d)
    (huc : uc = true → 28 ≤ c ∧ owner c ∈ active t e d)
    (hcov : active t e d = bundle a ua ∪ bundle b ub ∪ bundle c uc)
    {ct : Cert3} (hma : ct.a = a) (hmua : ct.ua = ua) (hmb : ct.b = b) (hmub : ct.ub = ub)
    (hmc : ct.c = c) (hmuc : ct.uc = uc) (hme : ct.e = e)
    (hchk : checkCert3 t.val (colsTab t.val) ct = true) : False := by
  subst hma hmua hmb hmub hmc hmuc hme
  simp only [checkCert3, Bool.and_eq_true] at hchk
  obtain ⟨⟨hce0, hks⟩, hcols⟩ := hchk
  have haI : ct.a < 179 := mem_range.mp (act_in t ct.e d haA)
  have hbI : ct.b < 179 := mem_range.mp (act_in t ct.e d hbA)
  have hcI : ct.c < 179 := mem_range.mp (act_in t ct.e d hcA)
  have hz : ∀ x < 171,
      (bundleZeroMask t.val ct.a ct.ua ||| bundleZeroMask t.val ct.b ct.ub ||| bundleZeroMask t.val ct.c ct.uc).testBit x = true →
      d x = 0 := by
    intro x _ hbit
    rw [Nat.testBit_or, Nat.testBit_or, Bool.or_eq_true, Bool.or_eq_true] at hbit
    rcases hbit with (h1 | h2) | h3
    · exact zero_of_bundleZeroMask h haA hua h1
    · exact zero_of_bundleZeroMask h hbA hub h2
    · exact zero_of_bundleZeroMask h hcA huc h3
  have hsum0 := zeroCert_sum_zero t hz hcols
  have hsub : active t ct.e d ⊆ I := act_in t ct.e d
  have hred : ∑ r ∈ active t ct.e d, (getS24 ct.cPack r : ℝ) * linOf (tabOf (tableOfIdx t) r) d = 0 := by
    rw [← hsum0]
    refine Finset.sum_subset hsub fun r hrI hrn => ?_
    by_cases hre : r = ct.e
    · subst hre; rw [beq_iff_eq.mp hce0, Int.cast_zero, zero_mul]
    · have h0 : linOf (tabOf (tableOfIdx t) r) d = 0 := by
        by_contra hnz
        exact hrn (mem_filter.mpr ⟨mem_erase.mpr ⟨hre, hrI⟩, hnz⟩)
      rw [h0, mul_zero]
  have hdisj1 : Disjoint (bundle ct.a ct.ua) (bundle ct.b ct.ub) := bundle_disjoint haI hbI hoab ct.ua ct.ub
  have hdisj2 : Disjoint (bundle ct.a ct.ua ∪ bundle ct.b ct.ub) (bundle ct.c ct.uc) :=
    disjoint_union_left.mpr ⟨bundle_disjoint haI hcI hoac ct.ua ct.uc, bundle_disjoint hbI hcI hobc ct.ub ct.uc⟩
  rw [hcov, Finset.sum_union hdisj2, Finset.sum_union hdisj1] at hred
  have hta : ct.ua = true → 28 ≤ ct.a ∧ linOf (tabOf (tableOfIdx t) (owner ct.a)) d = linOf (tabOf (tableOfIdx t) ct.a) d :=
    fun hu => ⟨(hua hu).1, tied_sub h (tab_sub_owner t haI) (h.bal ct.a haA) (h.bal (owner ct.a) (hua hu).2)⟩
  have htb : ct.ub = true → 28 ≤ ct.b ∧ linOf (tabOf (tableOfIdx t) (owner ct.b)) d = linOf (tabOf (tableOfIdx t) ct.b) d :=
    fun hu => ⟨(hub hu).1, tied_sub h (tab_sub_owner t hbI) (h.bal ct.b hbA) (h.bal (owner ct.b) (hub hu).2)⟩
  have htc : ct.uc = true → 28 ≤ ct.c ∧ linOf (tabOf (tableOfIdx t) (owner ct.c)) d = linOf (tabOf (tableOfIdx t) ct.c) d :=
    fun hu => ⟨(huc hu).1, tied_sub h (tab_sub_owner t hcI) (h.bal ct.c hcA) (h.bal (owner ct.c) (huc hu).2)⟩
  rw [bsum_scalar t haI hta, bsum_scalar t hbI htb, bsum_scalar t hcI htc] at hred
  have hna : linOf (tabOf (tableOfIdx t) ct.a) d ≠ 0 := (mem_filter.mp haA).2
  have hnb : linOf (tabOf (tableOfIdx t) ct.b) d ≠ 0 := (mem_filter.mp hbA).2
  have hnc : linOf (tabOf (tableOfIdx t) ct.c) d ≠ 0 := (mem_filter.mp hcA).2
  split_ifs at hks
  · obtain ⟨⟨hka, hkb⟩, hkc⟩ := Bool.and_eq_true_iff.mp hks |>.imp_left Bool.and_eq_true_iff.mp
    simp only [beq_iff_eq.mp hkb, beq_iff_eq.mp hkc, Int.cast_zero, zero_mul, add_zero, zero_add] at hred
    exact hna ((mul_eq_zero.mp hred).resolve_left (by exact_mod_cast bne_iff_ne.mp hka))
  · obtain ⟨⟨hka, hkb⟩, hkc⟩ := Bool.and_eq_true_iff.mp hks |>.imp_left Bool.and_eq_true_iff.mp
    simp only [beq_iff_eq.mp hka, beq_iff_eq.mp hkc, Int.cast_zero, zero_mul, add_zero, zero_add] at hred
    exact hnb ((mul_eq_zero.mp hred).resolve_left (by exact_mod_cast bne_iff_ne.mp hkb))
  · obtain ⟨⟨hka, hkb⟩, hkc⟩ := Bool.and_eq_true_iff.mp hks |>.imp_left Bool.and_eq_true_iff.mp
    simp only [beq_iff_eq.mp hka, beq_iff_eq.mp hkb, Int.cast_zero, zero_mul, add_zero, zero_add] at hred
    exact hnc ((mul_eq_zero.mp hred).resolve_left (by exact_mod_cast bne_iff_ne.mp hkc))

-- Precomputed bundle row info for fast SIMD checks
abbrev BRowZ := ℕ × ℕ × ℕ × V4Z × V4Z × V4Z × V4Z × ℕ × ℕ

def mkBRowZ (t i : ℕ) : BRowZ :=
  (i, tabMask t i, owner i, pZ1 t i, pZ2 t i, bZ1 t i true, bZ2 t i true, bitS i, bundleBit i true)

def browV1 (r : BRowZ) (u : Bool) : V4Z := if u then r.2.2.2.2.2.1 else r.2.2.2.1
def browV2 (r : BRowZ) (u : Bool) : V4Z := if u then r.2.2.2.2.2.2.1 else r.2.2.2.2.1
def browBit (r : BRowZ) (u : Bool) : ℕ := if u then r.2.2.2.2.2.2.2.2 else r.2.2.2.2.2.2.2.1

lemma brow_eq (t i : ℕ) (u : Bool) :
    browV1 (mkBRowZ t i) u = bZ1 t i u ∧
    browV2 (mkBRowZ t i) u = bZ2 t i u ∧
    browBit (mkBRowZ t i) u = bundleBit i u := by
  cases u <;> exact ⟨rfl, rfl, rfl⟩

-- Size 1 SIMD
def both1 (l0 l1 l2 l3 : ℤ) (fmask : ℕ) (u : V4Z) : ℕ :=
  bothF l0 l1 l2 l3 fmask (normalZ u e0Z e1Z) &&&
  bothF l0 l1 l2 l3 fmask (normalZ u e0Z e2Z) &&&
  bothF l0 l1 l2 l3 fmask (normalZ u e0Z e3Z) &&&
  bothF l0 l1 l2 l3 fmask (normalZ u e1Z e2Z) &&&
  bothF l0 l1 l2 l3 fmask (normalZ u e1Z e3Z) &&&
  bothF l0 l1 l2 l3 fmask (normalZ u e2Z e3Z)

def checkBundle1One (l10 l11 l12 l13 l20 l21 l22 l23 : ℤ) (fmask : ℕ) (ra : BRowZ) (ua : Bool) : Bool :=
  let allow := browBit ra ua
  let m1 := both1 l10 l11 l12 l13 fmask (browV1 ra ua)
  if (m1 &&& allow) == m1 then true
  else
    let m2 := both1 l20 l21 l22 l23 fmask (browV2 ra ua)
    let m12 := m1 &&& m2
    (m12 &&& allow) == m12

def checkBundle1Simd (t : ℕ) : Bool :=
  let allR := (List.range 179).map (mkBRowZ t)
  match lanesOf ((List.range 179).map (pZ1 t)), lanesOf ((List.range 179).map (pZ2 t)) with
  | (l10, l11, l12, l13), (l20, l21, l22, l23) =>
    let fmask := forbMask []
    allR.all fun ra =>
      checkBundle1One l10 l11 l12 l13 l20 l21 l22 l23 fmask ra false &&
      (if ra.1 < 28 then true else checkBundle1One l10 l11 l12 l13 l20 l21 l22 l23 fmask ra true)

-- Size 2 SIMD
def both2 (l0 l1 l2 l3 : ℤ) (fmask : ℕ) (u v : V4Z) : ℕ :=
  bothF l0 l1 l2 l3 fmask (normalZ u v e0Z) &&&
  bothF l0 l1 l2 l3 fmask (normalZ u v e1Z) &&&
  bothF l0 l1 l2 l3 fmask (normalZ u v e2Z) &&&
  bothF l0 l1 l2 l3 fmask (normalZ u v e3Z)

def excMask2 (certs2 : List Cert2) (a : ℕ) (ua : Bool) (b : ℕ) (ub : Bool) : ℕ :=
  certs2.foldl (fun acc ct =>
    if ct.a == a && ct.ua == ua && ct.b == b && ct.ub == ub then acc ||| bitS ct.e else acc) 0

lemma excMask2_bit (certs2 : List Cert2) (a : ℕ) (ua : Bool) (b : ℕ) (ub : Bool) {e : ℕ}
    (h : (excMask2 certs2 a ua b ub).testBit (posS e) = true) :
    ∃ ct ∈ certs2, ct.a = a ∧ ct.ua = ua ∧ ct.b = b ∧ ct.ub = ub ∧ ct.e = e := by
  have inj : Function.Injective posS := fun x y h => by unfold posS at h; omega
  have hgen : ∀ (L : List Cert2) (acc : ℕ),
      (L.foldl (fun a0 ct =>
        if ct.a == a && ct.ua == ua && ct.b == b && ct.ub == ub then a0 ||| bitS ct.e else a0) acc).testBit (posS e) = true →
      acc.testBit (posS e) = true ∨ ∃ ct ∈ L, ct.a = a ∧ ct.ua = ua ∧ ct.b = b ∧ ct.ub = ub ∧ ct.e = e := by
    intro L
    induction L with
    | nil => intro acc h0; exact Or.inl h0
    | cons x xs ih =>
      intro acc h0
      rw [List.foldl_cons] at h0
      rcases ih _ h0 with hacc | ⟨ct, hct, rest⟩
      · split_ifs at hacc with hcond
        · rw [Nat.testBit_or, Bool.or_eq_true] at hacc
          rcases hacc with h1 | h2
          · exact Or.inl h1
          · simp only [bitS, Nat.testBit_two_pow, inj.eq_iff, decide_eq_true_eq] at h2
            simp only [Bool.and_eq_true, beq_iff_eq] at hcond
            exact Or.inr ⟨x, by simp, hcond.1.1.1, hcond.1.1.2, hcond.1.2, hcond.2, h2⟩
        · exact Or.inl hacc
      · exact Or.inr ⟨ct, List.mem_cons_of_mem _ hct, rest⟩
  rcases hgen certs2 0 h with h0 | hex
  · simp at h0
  · exact hex

def checkPairB2One (l10 l11 l12 l13 l20 l21 l22 l23 : ℤ) (fmask : ℕ)
    (certs2 : List Cert2) (ra : BRowZ) (ua : Bool) (rb : BRowZ) (ub : Bool) : Bool :=
  let allow0 := browBit ra ua ||| browBit rb ub
  let m1 := both2 l10 l11 l12 l13 fmask (browV1 ra ua) (browV1 rb ub)
  if (m1 &&& allow0) == m1 then true
  else
    let m2 := both2 l20 l21 l22 l23 fmask (browV2 ra ua) (browV2 rb ub)
    let m12 := m1 &&& m2
    if (m12 &&& allow0) == m12 then true
    else
      let allow := allow0 ||| excMask2 certs2 ra.1 ua rb.1 ub
      (m12 &&& allow) == m12

def checkPairB2All (l10 l11 l12 l13 l20 l21 l22 l23 : ℤ) (fmask : ℕ)
    (certs2 : List Cert2) (ra rb : BRowZ) : Bool :=
  let a28 := decide (28 ≤ ra.1)
  let b28 := decide (28 ≤ rb.1)
  checkPairB2One l10 l11 l12 l13 l20 l21 l22 l23 fmask certs2 ra false rb false &&
  (!b28 || checkPairB2One l10 l11 l12 l13 l20 l21 l22 l23 fmask certs2 ra false rb true) &&
  (!a28 || checkPairB2One l10 l11 l12 l13 l20 l21 l22 l23 fmask certs2 ra true rb false) &&
  (!(a28 && b28) || checkPairB2One l10 l11 l12 l13 l20 l21 l22 l23 fmask certs2 ra true rb true)

def checkAllB2 (l10 l11 l12 l13 l20 l21 l22 l23 : ℤ) (fmask : ℕ)
    (certs2 : List Cert2) : List BRowZ → Bool
  | [] => true
  | ra :: rest =>
    (rest.all fun rb =>
      if rb.2.2.1 == ra.2.2.1 || ((ra.2.1 &&& rb.2.1) == 0) then true
      else checkPairB2All l10 l11 l12 l13 l20 l21 l22 l23 fmask certs2 ra rb) &&
    checkAllB2 l10 l11 l12 l13 l20 l21 l22 l23 fmask certs2 rest

def checkBundle2Simd (t : ℕ) (certs2 : List Cert2) : Bool :=
  let allR := (List.range 179).map (mkBRowZ t)
  match lanesOf ((List.range 179).map (pZ1 t)), lanesOf ((List.range 179).map (pZ2 t)) with
  | (l10, l11, l12, l13), (l20, l21, l22, l23) =>
    checkAllB2 l10 l11 l12 l13 l20 l21 l22 l23 (forbMask []) certs2 allR

lemma checkAllB2_spec {l10 l11 l12 l13 l20 l21 l22 l23 : ℤ} {fmask : ℕ} {certs2 : List Cert2} :
    ∀ {l : List BRowZ}, l.Pairwise (fun x y => x.1 < y.1) →
      checkAllB2 l10 l11 l12 l13 l20 l21 l22 l23 fmask certs2 l = true →
      ∀ ra ∈ l, ∀ rb ∈ l, ra.1 < rb.1 → rb.2.2.1 ≠ ra.2.2.1 → (ra.2.1 &&& rb.2.1) ≠ 0 →
        checkPairB2All l10 l11 l12 l13 l20 l21 l22 l23 fmask certs2 ra rb = true
  | [], _, _, _, h, _, _, _, _, _ => by simp at h
  | x :: xs, hpw, hok, ra, hra, rb, hrb, hab, hpo, hbm => by
      simp only [checkAllB2, Bool.and_eq_true] at hok
      rw [List.pairwise_cons] at hpw
      rcases List.mem_cons.mp hra with rfl | hra_tl
      · rcases List.mem_cons.mp hrb with rfl | hrb_tl
        · omega
        · have h1 := List.all_eq_true.mp hok.1 rb hrb_tl
          have hf : (rb.2.2.1 == ra.2.2.1 || ((ra.2.1 &&& rb.2.1) == 0)) = false := by simp [hpo, hbm]
          rw [hf] at h1; exact h1
      · rcases List.mem_cons.mp hrb with rfl | hrb_tl
        · have := hpw.1 ra hra_tl; omega
        · exact checkAllB2_spec hpw.2 hok.2 ra hra_tl rb hrb_tl hab hpo hbm

-- Size 3 SIMD (non-(false,false,false) masks; (false,false,false) comes from OA04Proof.surv_strong_*)
def excMask3 (certs3 : List Cert3) (a : ℕ) (ua : Bool) (b : ℕ) (ub : Bool) (c : ℕ) (uc : Bool) : ℕ :=
  certs3.foldl (fun acc ct =>
    if ct.a == a && ct.ua == ua && ct.b == b && ct.ub == ub && ct.c == c && ct.uc == uc
    then acc ||| bitS ct.e else acc) 0

lemma excMask3_bit (certs3 : List Cert3) (a : ℕ) (ua : Bool) (b : ℕ) (ub : Bool) (c : ℕ) (uc : Bool) {e : ℕ}
    (h : (excMask3 certs3 a ua b ub c uc).testBit (posS e) = true) :
    ∃ ct ∈ certs3, ct.a = a ∧ ct.ua = ua ∧ ct.b = b ∧ ct.ub = ub ∧ ct.c = c ∧ ct.uc = uc ∧ ct.e = e := by
  have inj : Function.Injective posS := fun x y h => by unfold posS at h; omega
  have hgen : ∀ (L : List Cert3) (acc : ℕ),
      (L.foldl (fun a0 ct =>
        if ct.a == a && ct.ua == ua && ct.b == b && ct.ub == ub && ct.c == c && ct.uc == uc
        then a0 ||| bitS ct.e else a0) acc).testBit (posS e) = true →
      acc.testBit (posS e) = true ∨
        ∃ ct ∈ L, ct.a = a ∧ ct.ua = ua ∧ ct.b = b ∧ ct.ub = ub ∧ ct.c = c ∧ ct.uc = uc ∧ ct.e = e := by
    intro L
    induction L with
    | nil => intro acc h0; exact Or.inl h0
    | cons x xs ih =>
      intro acc h0
      rw [List.foldl_cons] at h0
      rcases ih _ h0 with hacc | ⟨ct, hct, rest⟩
      · split_ifs at hacc with hcond
        · rw [Nat.testBit_or, Bool.or_eq_true] at hacc
          rcases hacc with h1 | h2
          · exact Or.inl h1
          · simp only [bitS, Nat.testBit_two_pow, inj.eq_iff, decide_eq_true_eq] at h2
            simp only [Bool.and_eq_true, beq_iff_eq] at hcond
            exact Or.inr ⟨x, by simp, hcond.1.1.1.1.1, hcond.1.1.1.1.2, hcond.1.1.1.2,
              hcond.1.1.2, hcond.1.2, hcond.2, h2⟩
        · exact Or.inl hacc
      · exact Or.inr ⟨ct, List.mem_cons_of_mem _ hct, rest⟩
  rcases hgen certs3 0 h with h0 | hex
  · simp at h0
  · exact hex

def checkTripleB3One (l10 l11 l12 l13 l20 l21 l22 l23 : ℤ) (fmask : ℕ)
    (certs3 : List Cert3) (ra : BRowZ) (ua : Bool) (rb : BRowZ) (ub : Bool) (rc : BRowZ) (uc : Bool) : Bool :=
  let allow0 := browBit ra ua ||| browBit rb ub ||| browBit rc uc
  let m1 := bothF l10 l11 l12 l13 fmask (normalZ (browV1 ra ua) (browV1 rb ub) (browV1 rc uc))
  if (m1 &&& allow0) == m1 then true
  else
    let m2 := bothF l20 l21 l22 l23 fmask (normalZ (browV2 ra ua) (browV2 rb ub) (browV2 rc uc))
    let m12 := m1 &&& m2
    if (m12 &&& allow0) == m12 then true
    else
      let allow := allow0 ||| excMask3 certs3 ra.1 ua rb.1 ub rc.1 uc
      (m12 &&& allow) == m12

def checkTripleB3All (l10 l11 l12 l13 l20 l21 l22 l23 : ℤ) (fmask : ℕ)
    (certs3 : List Cert3) (ra rb rc : BRowZ) : Bool :=
  let a28 := decide (28 ≤ ra.1)
  let b28 := decide (28 ≤ rb.1)
  let c28 := decide (28 ≤ rc.1)
  (!c28 || checkTripleB3One l10 l11 l12 l13 l20 l21 l22 l23 fmask certs3 ra false rb false rc true) &&
  (!b28 || checkTripleB3One l10 l11 l12 l13 l20 l21 l22 l23 fmask certs3 ra false rb true rc false) &&
  (!(b28 && c28) || checkTripleB3One l10 l11 l12 l13 l20 l21 l22 l23 fmask certs3 ra false rb true rc true) &&
  (!a28 || checkTripleB3One l10 l11 l12 l13 l20 l21 l22 l23 fmask certs3 ra true rb false rc false) &&
  (!(a28 && c28) || checkTripleB3One l10 l11 l12 l13 l20 l21 l22 l23 fmask certs3 ra true rb false rc true) &&
  (!(a28 && b28) || checkTripleB3One l10 l11 l12 l13 l20 l21 l22 l23 fmask certs3 ra true rb true rc false) &&
  (!(a28 && b28 && c28) || checkTripleB3One l10 l11 l12 l13 l20 l21 l22 l23 fmask certs3 ra true rb true rc true)

def checkAdjCB3 (l10 l11 l12 l13 l20 l21 l22 l23 : ℤ) (fmask : ℕ)
    (certs3 : List Cert3) (ra rb : BRowZ) : List BRowZ → Bool
  | [] => true
  | rc :: rest =>
    (if rc.2.2.1 == rb.2.2.1 || ((rb.2.1 &&& rc.2.1) == 0) then true
     else checkTripleB3All l10 l11 l12 l13 l20 l21 l22 l23 fmask certs3 ra rb rc) &&
    checkAdjCB3 l10 l11 l12 l13 l20 l21 l22 l23 fmask certs3 ra rb rest

def checkAdjBB3 (l10 l11 l12 l13 l20 l21 l22 l23 : ℤ) (fmask : ℕ)
    (certs3 : List Cert3) (ra : BRowZ) : List BRowZ → Bool
  | [] => true
  | rb :: rest =>
    checkAdjCB3 l10 l11 l12 l13 l20 l21 l22 l23 fmask certs3 ra rb rest &&
    checkAdjBB3 l10 l11 l12 l13 l20 l21 l22 l23 fmask certs3 ra rest

def checkAllB3Slice (l10 l11 l12 l13 l20 l21 l22 l23 : ℤ) (fmask : ℕ)
    (certs3 : List Cert3) (lo hi : ℕ) : List BRowZ → Bool
  | [] => true
  | ra :: rest =>
    if hi ≤ ra.1 then true
    else
      (if ra.1 < lo then true
       else
         let adj := rest.filter fun rb => rb.2.2.1 != ra.2.2.1 && ((ra.2.1 &&& rb.2.1) != 0)
         checkAdjBB3 l10 l11 l12 l13 l20 l21 l22 l23 fmask certs3 ra adj) &&
      checkAllB3Slice l10 l11 l12 l13 l20 l21 l22 l23 fmask certs3 lo hi rest

def checkBundle3Slice (t lo hi : ℕ) (certs3 : List Cert3) : Bool :=
  let allR := (List.range 179).map (mkBRowZ t)
  match lanesOf ((List.range 179).map (pZ1 t)), lanesOf ((List.range 179).map (pZ2 t)) with
  | (l10, l11, l12, l13), (l20, l21, l22, l23) =>
    checkAllB3Slice l10 l11 l12 l13 l20 l21 l22 l23 (forbMask []) certs3 lo hi allR

lemma checkAdjCB3_spec {l10 l11 l12 l13 l20 l21 l22 l23 : ℤ} {fmask : ℕ} {certs3 : List Cert3} {ra rb : BRowZ} :
    ∀ {l : List BRowZ}, checkAdjCB3 l10 l11 l12 l13 l20 l21 l22 l23 fmask certs3 ra rb l = true →
      ∀ rc ∈ l, rc.2.2.1 ≠ rb.2.2.1 → (rb.2.1 &&& rc.2.1) ≠ 0 →
        checkTripleB3All l10 l11 l12 l13 l20 l21 l22 l23 fmask certs3 ra rb rc = true
  | [], _, _, h, _, _ => by simp at h
  | x :: xs, hok, rc, hmem, hpo, hbm => by
      simp only [checkAdjCB3, Bool.and_eq_true] at hok
      rcases List.mem_cons.mp hmem with rfl | htl
      · have hf : (rc.2.2.1 == rb.2.2.1 || ((rb.2.1 &&& rc.2.1) == 0)) = false := by simp [hpo, hbm]
        rw [hf] at hok; exact hok.1
      · exact checkAdjCB3_spec hok.2 rc htl hpo hbm

lemma checkAdjBB3_spec {l10 l11 l12 l13 l20 l21 l22 l23 : ℤ} {fmask : ℕ} {certs3 : List Cert3} {ra : BRowZ} :
    ∀ {l : List BRowZ}, l.Pairwise (fun x y => x.1 < y.1) →
      checkAdjBB3 l10 l11 l12 l13 l20 l21 l22 l23 fmask certs3 ra l = true →
      ∀ rb ∈ l, ∀ rc ∈ l, rb.1 < rc.1 → rc.2.2.1 ≠ rb.2.2.1 → (rb.2.1 &&& rc.2.1) ≠ 0 →
        checkTripleB3All l10 l11 l12 l13 l20 l21 l22 l23 fmask certs3 ra rb rc = true
  | [], _, _, _, h, _, _, _, _, _ => by simp at h
  | x :: xs, hpw, hok, rb, hrb, rc, hrc, hlt, hpo, hbm => by
      simp only [checkAdjBB3, Bool.and_eq_true] at hok
      rw [List.pairwise_cons] at hpw
      rcases List.mem_cons.mp hrb with rfl | hrb_tl
      · rcases List.mem_cons.mp hrc with rfl | hrc_tl
        · omega
        · exact checkAdjCB3_spec hok.1 rc hrc_tl hpo hbm
      · rcases List.mem_cons.mp hrc with rfl | hrc_tl
        · have := hpw.1 rb hrb_tl; omega
        · exact checkAdjBB3_spec hpw.2 hok.2 rb hrb_tl rc hrc_tl hlt hpo hbm

lemma checkAllB3Slice_spec {l10 l11 l12 l13 l20 l21 l22 l23 : ℤ} {fmask : ℕ}
    {certs3 : List Cert3} {lo hi : ℕ} :
    ∀ {l : List BRowZ}, l.Pairwise (fun x y => x.1 < y.1) →
      checkAllB3Slice l10 l11 l12 l13 l20 l21 l22 l23 fmask certs3 lo hi l = true →
      ∀ ra ∈ l, lo ≤ ra.1 → ra.1 < hi → ∀ rb ∈ l, ∀ rc ∈ l, ra.1 < rb.1 → rb.1 < rc.1 →
        rb.2.2.1 ≠ ra.2.2.1 → (ra.2.1 &&& rb.2.1) ≠ 0 →
        rc.2.2.1 ≠ ra.2.2.1 → (ra.2.1 &&& rc.2.1) ≠ 0 →
        rc.2.2.1 ≠ rb.2.2.1 → (rb.2.1 &&& rc.2.1) ≠ 0 →
        checkTripleB3All l10 l11 l12 l13 l20 l21 l22 l23 fmask certs3 ra rb rc = true
  | [], _, _, _, h, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => by simp at h
  | x :: xs, hpw, hok, ra, hra, hlo, hhi, rb, hrb, rc, hrc, hab, hbc, hpab, hmab, hpac, hmac, hpbc, hmbc => by
      rw [List.pairwise_cons] at hpw
      have hxlt : x.1 < hi := by
        rcases List.mem_cons.mp hra with rfl | hra_tl
        · exact hhi
        · exact lt_trans (hpw.1 ra hra_tl) hhi
      have hnhi : ¬ hi ≤ x.1 := by omega
      simp only [checkAllB3Slice, hnhi, ↓reduceIte, Bool.and_eq_true] at hok
      rcases List.mem_cons.mp hra with rfl | hra_tl
      · have hnlo : ¬ ra.1 < lo := by omega
        simp only [hnlo, ↓reduceIte] at hok
        rcases List.mem_cons.mp hrb with rfl | hrb_tl
        · omega
        · rcases List.mem_cons.mp hrc with rfl | hrc_tl
          · omega
          · have hrb_adj : rb ∈ xs.filter (fun r => r.2.2.1 != ra.2.2.1 && ((ra.2.1 &&& r.2.1) != 0)) := by
              rw [List.mem_filter]; exact ⟨hrb_tl, by simp [hpab, hmab]⟩
            have hrc_adj : rc ∈ xs.filter (fun r => r.2.2.1 != ra.2.2.1 && ((ra.2.1 &&& r.2.1) != 0)) := by
              rw [List.mem_filter]; exact ⟨hrc_tl, by simp [hpac, hmac]⟩
            exact checkAdjBB3_spec (hpw.2.filter _) hok.1 rb hrb_adj rc hrc_adj hbc hpbc hmbc
      · rcases List.mem_cons.mp hrb with rfl | hrb_tl
        · have := hpw.1 ra hra_tl; omega
        · rcases List.mem_cons.mp hrc with rfl | hrc_tl
          · have := hpw.1 ra hra_tl; omega
          · exact checkAllB3Slice_spec hpw.2 hok.2 ra hra_tl hlo hhi rb hrb_tl rc hrc_tl
              hab hbc hpab hmab hpac hmac hpbc hmbc

-- Master clique recovery theorem
set_option maxHeartbeats 2000000 in
lemma recover_clique_of_checks (t : Fin 64) {e : ℕ} {m d : ℕ → ℝ}
    (he : e ∈ I) (h : Scene t e m d)
    (pairs : ∀ i ∈ active t e d, ∀ j ∈ active t e d, ¬ Disjoint (tabOf (tableOfIdx t) i) (tabOf (tableOfIdx t) j))
    (hns : checkNoSubNonPar t.val = true)
    (hbnd : checkBoundBundle t.val = true)
    (h04 : checkSimdFast t.val [] = true)
    (h1 : checkBundle1Simd t.val = true)
    (certs2 : List Cert2) (hc2 : certs2.all (checkCert2 t.val (colsTab t.val)) = true)
    (h2 : checkBundle2Simd t.val certs2 = true)
    (certs3 : List Cert3) (hc3 : certs3.all (checkCert3 t.val (colsTab t.val)) = true)
    (h3 : ∀ a < 179, ∃ lo hi, lo ≤ a ∧ a < hi ∧ checkBundle3Slice t.val lo hi certs3 = true) :
    ∀ x ∈ D, d x = 0 := by
  classical
  let i0 : Fin 2 := ⟨t.val / 32, by omega⟩
  let i1 : Fin 8 := ⟨(t.val / 4) % 8, by omega⟩
  let i2 : Fin 4 := ⟨t.val % 4, by omega⟩
  have ht_eq : i0.val * 32 + i1.val * 4 + i2.val = t.val := by dsimp only [i0, i1, i2]; omega
  have heI : e < 179 := mem_range.mp he
  set F := active t e d
  have hF_sub : F ⊆ I := act_in t e d
  have htouch_mask : ∀ a ∈ F, ∀ b ∈ F, (tabMask t.val a &&& tabMask t.val b) ≠ 0 := by
    intro a ha b hb
    obtain ⟨x, hxa, hxb⟩ := not_disjoint_iff.mp (pairs a ha b hb)
    have haI : a < 179 := mem_range.mp (hF_sub ha)
    have hbI : b < 179 := mem_range.mp (hF_sub hb)
    exact band_ne_zero_of_bit ((tabMask_testBit_iff t haI x).mpr hxa) ((tabMask_testBit_iff t hbI x).mpr hxb)
  -- Define reps and paired
  let reps : Finset ℕ := F.filter fun i => ∀ j ∈ F, owner j = owner i → j ≤ i
  let paired (i : ℕ) : Bool := decide (28 ≤ i ∧ owner i ∈ F)
  have hreps_sub : reps ⊆ F := filter_subset _ _
  have hreps_inj : Set.InjOn owner (reps : Set ℕ) := by
    intro i hi j hj heq
    obtain ⟨hiF, hmaxi⟩ := mem_filter.mp hi
    obtain ⟨hjF, hmaxj⟩ := mem_filter.mp hj
    exact le_antisymm (hmaxj i hiF heq) (hmaxi j hjF heq.symm)
  have hpar_touch : ∀ a ∈ reps, ∀ b ∈ reps, a ≠ b → parTouch (owner a) (owner b) = true := by
    intro a ha b hb hab
    have hne_p : owner a ≠ owner b := fun eq => hab (hreps_inj ha hb eq)
    have haI : a < 179 := mem_range.mp (hF_sub (hreps_sub ha))
    have hbI : b < 179 := mem_range.mp (hF_sub (hreps_sub hb))
    obtain ⟨x, hxa, hxb⟩ := not_disjoint_iff.mp (pairs a (hreps_sub ha) b (hreps_sub hb))
    have hpa := tab_sub_owner t haI hxa
    have hpb := tab_sub_owner t hbI hxb
    have hnz : (om (owner a) &&& om (owner b)) ≠ 0 :=
      band_ne_zero_of_bit ((om_testBit_iff_tab t (parent_isFix (owner_lt ⟨a, haI⟩)) x).mpr hpa)
        ((om_testBit_iff_tab t (parent_isFix (owner_lt ⟨b, hbI⟩)) x).mpr hpb)
    simp [parTouch, hne_p, hnz]
  have hreps_le3 : reps.card ≤ 3 := by
    by_contra hbig; push Not at hbig
    obtain ⟨a, b, c, r, ha, hb, hc, hr, ab, ac, ar, bc, br, cr⟩ := Finset.three_lt_card_iff.mp hbig
    have haI : a < 179 := mem_range.mp (hF_sub (hreps_sub ha))
    have hbI : b < 179 := mem_range.mp (hF_sub (hreps_sub hb))
    have hcI : c < 179 := mem_range.mp (hF_sub (hreps_sub hc))
    have hrI : r < 179 := mem_range.mp (hF_sub (hreps_sub hr))
    exact noFour_par ⟨owner a, owner_lt ⟨a, haI⟩⟩ ⟨owner b, owner_lt ⟨b, hbI⟩⟩
      ⟨owner c, owner_lt ⟨c, hcI⟩⟩ ⟨owner r, owner_lt ⟨r, hrI⟩⟩
      (hpar_touch a ha b hb ab) (hpar_touch a ha c hc ac) (hpar_touch a ha r hr ar)
      (hpar_touch b hb c hc bc) (hpar_touch b hb r hr br) (hpar_touch c hc r hr cr)
  have hcover : ∀ r ∈ F, ∃ i ∈ reps, r ∈ bundle i (paired i) := by
    intro r hr
    let S := F.filter fun j => owner j = owner r
    have hSne : S.Nonempty := ⟨r, mem_filter.mpr ⟨hr, rfl⟩⟩
    let i := S.max' hSne
    have hiS : i ∈ S := max'_mem S hSne
    obtain ⟨hiF, hio⟩ := mem_filter.mp hiS
    have hiR : i ∈ reps := mem_filter.mpr ⟨hiF, fun j hj hjo =>
      le_max' S j (mem_filter.mpr ⟨hj, hjo.trans hio⟩)⟩
    refine ⟨i, hiR, ?_⟩
    have hrle : r ≤ i := le_max' S r (mem_filter.mpr ⟨hr, rfl⟩)
    rcases hrle.eq_or_lt with hreq | hrlt
    · rw [hreq]; cases paired i <;> simp [bundle]
    · have hrI : r < 179 := mem_range.mp (hF_sub hr)
      have hiI : i < 179 := mem_range.mp (hF_sub hiF)
      obtain ⟨hro, hi28⟩ := owner_of_touch_lt hns hrI hiI hrlt hio.symm (htouch_mask r hr i hiF)
      have hoF : owner i ∈ F := hro ▸ hr
      have hp : paired i = true := by simp [paired, hi28, hoF]
      simp [hp, bundle, hro]
  have hbundle_sub_F : ∀ i ∈ reps, bundle i (paired i) ⊆ F := by
    intro i hi
    have hiF := hreps_sub hi
    by_cases hp : paired i = true
    · have h28o : 28 ≤ i ∧ owner i ∈ F := by simpa [paired] using hp
      simp [bundle, hp, insert_subset_iff, hiF, h28o.2]
    · simp [bundle, hp, hiF]
  have hpaired_spec : ∀ i ∈ reps, paired i = true → 28 ≤ i ∧ owner i ∈ F := by
    intro i _ hp; simpa [paired] using hp
  have hpaired_tied : ∀ i ∈ reps, paired i = true →
      28 ≤ i ∧ linOf (tabOf (tableOfIdx t) (owner i)) d = linOf (tabOf (tableOfIdx t) i) d := by
    intro i hi hp
    have h28o := hpaired_spec i hi hp
    have hiI : i < 179 := mem_range.mp (hF_sub (hreps_sub hi))
    exact ⟨h28o.1, tied_sub h (tab_sub_owner t hiI) (h.bal i (hreps_sub hi)) (h.bal (owner i) h28o.2)⟩
  obtain ⟨hbnd_p, hbnd_b⟩ := boundBundle_spec hbnd
  have hbnd1 : ∀ i < 179, boundV4 (pZ1 t.val i) := fun i hi => (hbnd_p i hi).1
  have hbnd2 : ∀ i < 179, boundV4 (pZ2 t.val i) := fun i hi => (hbnd_p i hi).2
  have hann1 : ∀ m : Fin 4, ∑ r ∈ I, (coordZ (pZ1 t.val r) m : ℝ) * linOf (tabOf (tableOfIdx t) r) d = 0 := by
    intro m; have := pZ1_annihilate i0 i1 i2 d m; rwa [ht_eq] at this
  have hann2 : ∀ m : Fin 4, ∑ r ∈ I, (coordZ (pZ2 t.val r) m : ℝ) * linOf (tabOf (tableOfIdx t) r) d = 0 := by
    intro m; have := pZ2_annihilate i0 i1 i2 d m; rwa [ht_eq] at this
  have he_not_F : e ∉ F := fun hmem => (mem_erase.mp (mem_filter.mp hmem).1).1 rfl
  have hsum_Fe : ∀ (g : ℕ → V4Z),
      (∀ m : Fin 4, ∑ r ∈ I, (coordZ (g r) m : ℝ) * linOf (tabOf (tableOfIdx t) r) d = 0) →
      ∀ m : Fin 4, (∑ r ∈ F, (coordZ (g r) m : ℝ) * linOf (tabOf (tableOfIdx t) r) d) +
        (coordZ (g e) m : ℝ) * linOf (tabOf (tableOfIdx t) e) d = 0 := by
    intro g hg m
    have hsub : insert e F ⊆ I := insert_subset he hF_sub
    have hs := hg m
    rw [← sum_subset hsub] at hs
    · rw [sum_insert he_not_F] at hs; linarith
    · intro r hrI hrn
      have hne : r ≠ e := fun h0 => hrn (h0 ▸ mem_insert_self e F)
      have h0 : linOf (tabOf (tableOfIdx t) r) d = 0 := by
        by_contra hnz
        exact hrn (mem_insert_of_mem (mem_filter.mpr ⟨mem_erase.mpr ⟨hne, hrI⟩, hnz⟩))
      rw [h0, mul_zero]
  set L1 := lanesOf ((List.range 179).map (pZ1 t.val))
  set L2 := lanesOf ((List.range 179).map (pZ2 t.val))
  set allB : List BRowZ := (List.range 179).map (mkBRowZ t.val)
  have hpw_allB : allB.Pairwise (fun x y => x.1 < y.1) := by
    dsimp only [allB]; rw [List.pairwise_map]; exact List.pairwise_lt_range
  have hmem_allB : ∀ k, k < 179 → mkBRowZ t.val k ∈ allB := fun k hk =>
    List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩
  -- Prove F = ∅ by cases on reps.card ∈ {0, 1, 2, 3}
  have hF_empty : F = ∅ := by
    have hrc : reps.card = 0 ∨ reps.card = 1 ∨ reps.card = 2 ∨ reps.card = 3 := by omega
    rcases hrc with h0 | h1c | h2c | h3c
    · apply eq_empty_iff_forall_notMem.mpr
      intro r hr
      obtain ⟨i, hiR, _⟩ := hcover r hr
      rw [card_eq_zero.mp h0] at hiR
      exact notMem_empty i hiR
    · -- Size 1
      exfalso
      obtain ⟨a, ha_eq⟩ := card_eq_one.mp h1c
      have haR : a ∈ reps := by rw [ha_eq]; simp
      have haF : a ∈ F := hreps_sub haR
      have haI : a < 179 := mem_range.mp (hF_sub haF)
      have hFeq : F = bundle a (paired a) := by
        apply Subset.antisymm
        · intro r hr; obtain ⟨i, hiR, hrb⟩ := hcover r hr
          rw [ha_eq, mem_singleton] at hiR; rwa [hiR] at hrb
        · exact hbundle_sub_F a haR
      have he_nb : e ∉ bundle a (paired a) := hFeq ▸ he_not_F
      have ha_chk : checkBundle1One L1.1 L1.2.1 L1.2.2.1 L1.2.2.2 L2.1 L2.2.1 L2.2.2.1 L2.2.2.2
          (forbMask []) (mkBRowZ t.val a) (paired a) = true := by
        dsimp only [checkBundle1Simd] at h1
        have hrow := List.all_eq_true.mp h1 (mkBRowZ t.val a) (hmem_allB a haI)
        obtain ⟨hf, ht⟩ := Bool.and_eq_true_iff.mp hrow
        cases hp : paired a with
        | false => exact hf
        | true =>
          have h28 : 28 ≤ a := (hpaired_spec a haR hp).1
          have hlt : ¬ a < 28 := by omega
          simpa [mkBRowZ, hlt] using ht
      have hallow_f : (browBit (mkBRowZ t.val a) (paired a)).testBit (posS e) = false := by
        rw [(brow_eq t.val a (paired a)).2.2]; exact bundleBit_false he_nb
      have hbu1 : boundV4 (bZ1 t.val a (paired a)) := (hbnd_b a haI (paired a) (fun hp => (hpaired_spec a haR hp).1)).1
      have hbu2 : boundV4 (bZ2 t.val a (paired a)) := (hbnd_b a haI (paired a) (fun hp => (hpaired_spec a haR hp).1)).2
      have hbit_both1 : ∀ (g : ℕ → V4Z) (u : V4Z) (hg : ∀ i < 179, boundV4 (g i)) (hu : boundV4 u),
          (∀ v1 v2, (v1 = e0Z ∧ v2 = e1Z) ∨ (v1 = e0Z ∧ v2 = e2Z) ∨ (v1 = e0Z ∧ v2 = e3Z) ∨
            (v1 = e1Z ∧ v2 = e2Z) ∨ (v1 = e1Z ∧ v2 = e3Z) ∨ (v1 = e2Z ∧ v2 = e3Z) → volZ u v1 v2 (g e) = 0) →
          let L := lanesOf ((List.range 179).map g)
          (both1 L.1 L.2.1 L.2.2.1 L.2.2.2 (forbMask []) u).testBit (posS e) = true := by
        intro g u hg hu hall L
        have b01 := zero_bit_univ g hg hu boundV4_e0 boundV4_e1 [] heI (by simp) (hall e0Z e1Z (by simp))
        have b02 := zero_bit_univ g hg hu boundV4_e0 boundV4_e2 [] heI (by simp) (hall e0Z e2Z (by simp))
        have b03 := zero_bit_univ g hg hu boundV4_e0 boundV4_e3 [] heI (by simp) (hall e0Z e3Z (by simp))
        have b12 := zero_bit_univ g hg hu boundV4_e1 boundV4_e2 [] heI (by simp) (hall e1Z e2Z (by simp))
        have b13 := zero_bit_univ g hg hu boundV4_e1 boundV4_e3 [] heI (by simp) (hall e1Z e3Z (by simp))
        have b23 := zero_bit_univ g hg hu boundV4_e2 boundV4_e3 [] heI (by simp) (hall e2Z e3Z (by simp))
        dsimp only at b01 b02 b03 b12 b13 b23
        simp only [both1, Nat.testBit_and, L, b01, b02, b03, b12, b13, b23]
        rfl
      have hnz_exists :
          (∃ v1 v2 : V4Z, volZ (bZ1 t.val a (paired a)) v1 v2 (pZ1 t.val e) ≠ 0) ∨
          (∃ v1 v2 : V4Z, volZ (bZ2 t.val a (paired a)) v1 v2 (pZ2 t.val e) ≠ 0) := by
        by_contra hall0
        push Not at hall0
        have hm1 : (both1 L1.1 L1.2.1 L1.2.2.1 L1.2.2.2 (forbMask []) (bZ1 t.val a (paired a))).testBit (posS e) = true :=
          hbit_both1 (pZ1 t.val) _ hbnd1 hbu1 (fun v1 v2 _ => hall0.1 v1 v2)
        have hm2 : (both1 L2.1 L2.2.1 L2.2.2.1 L2.2.2.2 (forbMask []) (bZ2 t.val a (paired a))).testBit (posS e) = true :=
          hbit_both1 (pZ2 t.val) _ hbnd2 hbu2 (fun v1 v2 _ => hall0.2 v1 v2)
        dsimp only [checkBundle1One] at ha_chk
        rw [(brow_eq t.val a (paired a)).1, (brow_eq t.val a (paired a)).2.1] at ha_chk
        split_ifs at ha_chk with h1'
        · have hc := congrArg (fun n : ℕ => n.testBit (posS e)) (beq_iff_eq.mp h1')
          rw [Nat.testBit_and, hm1, hallow_f] at hc; cases hc
        · have hc := congrArg (fun n : ℕ => n.testBit (posS e)) (beq_iff_eq.mp ha_chk)
          rw [Nat.testBit_and, Nat.testBit_and, hm1, hm2, hallow_f] at hc; cases hc
      have hmk_eq1 : ∀ (g : ℕ → V4Z) (v1 v2 : V4Z),
          (∀ m : Fin 4, ∑ r ∈ I, (coordZ (g r) m : ℝ) * linOf (tabOf (tableOfIdx t) r) d = 0) →
          equationZ (if paired a then v4Add (g a) (g (owner a)) else g a) v1 v2 (g e)
            (linOf (tabOf (tableOfIdx t) a) d) 0 0 (linOf (tabOf (tableOfIdx t) e) d) := by
        intro g v1 v2 hg m
        have hs := hsum_Fe g hg m
        rw [hFeq, bsum_v4 t haI (hpaired_tied a haR) g m] at hs
        linarith
      have ha0 : linOf (tabOf (tableOfIdx t) a) d = 0 := by
        rcases hnz_exists with ⟨v1, v2, hv⟩ | ⟨v1, v2, hv⟩
        · exact (independentZ hv (hmk_eq1 (pZ1 t.val) v1 v2 hann1)).1
        · exact (independentZ hv (hmk_eq1 (pZ2 t.val) v1 v2 hann2)).1
      exact (mem_filter.mp haF).2 ha0
    · -- Size 2
      exfalso
      let fR := reps.orderEmbOfFin h2c
      let a := fR ⟨0, by omega⟩; let b := fR ⟨1, by omega⟩
      have hab : a < b := fR.strictMono (Fin.mk_lt_mk.mpr (by omega))
      have haR : a ∈ reps := reps.orderEmbOfFin_mem h2c ⟨0, by omega⟩
      have hbR : b ∈ reps := reps.orderEmbOfFin_mem h2c ⟨1, by omega⟩
      have haF : a ∈ F := hreps_sub haR
      have hbF : b ∈ F := hreps_sub hbR
      have haI : a < 179 := mem_range.mp (hF_sub haF)
      have hbI : b < 179 := mem_range.mp (hF_sub hbF)
      have hReq : reps = {a, b} := by
        refine Eq.symm (eq_of_subset_of_card_le ?_ ?_)
        · simp [insert_subset_iff, haR, hbR]
        · rw [h2c, card_pair (by omega)]
      have hFeq : F = bundle a (paired a) ∪ bundle b (paired b) := by
        apply Subset.antisymm
        · intro r hr; obtain ⟨i, hiR, hrb⟩ := hcover r hr
          rw [hReq, mem_insert, mem_singleton] at hiR
          rcases hiR with rfl | rfl
          · exact mem_union_left _ hrb
          · exact mem_union_right _ hrb
        · exact union_subset (hbundle_sub_F a haR) (hbundle_sub_F b hbR)
      have hoab : owner a ≠ owner b := fun eq => (by omega : a ≠ b) (hreps_inj haR hbR eq)
      have hmab : (tabMask t.val a &&& tabMask t.val b) ≠ 0 := htouch_mask a haF b hbF
      have he_na : e ∉ bundle a (paired a) := fun hmem => he_not_F (hFeq ▸ mem_union_left _ hmem)
      have he_nb : e ∉ bundle b (paired b) := fun hmem => he_not_F (hFeq ▸ mem_union_right _ hmem)
      have hpair_all : checkPairB2All L1.1 L1.2.1 L1.2.2.1 L1.2.2.2 L2.1 L2.2.1 L2.2.2.1 L2.2.2.2
          (forbMask []) certs2 (mkBRowZ t.val a) (mkBRowZ t.val b) = true := by
        dsimp only [checkBundle2Simd] at h2
        exact checkAllB2_spec hpw_allB h2 (mkBRowZ t.val a) (hmem_allB a haI)
          (mkBRowZ t.val b) (hmem_allB b hbI) hab hoab.symm hmab
      have hpair_one : checkPairB2One L1.1 L1.2.1 L1.2.2.1 L1.2.2.2 L2.1 L2.2.1 L2.2.2.1 L2.2.2.2
          (forbMask []) certs2 (mkBRowZ t.val a) (paired a) (mkBRowZ t.val b) (paired b) = true := by
        simp only [checkPairB2All, Bool.and_eq_true] at hpair_all
        cases hpa : paired a <;> cases hpb : paired b
        · exact hpair_all.1.1.1
        · have hb28 : 28 ≤ b := (hpaired_spec b hbR hpb).1
          simpa [mkBRowZ, hb28] using hpair_all.1.1.2
        · have ha28 : 28 ≤ a := (hpaired_spec a haR hpa).1
          simpa [mkBRowZ, ha28] using hpair_all.1.2
        · have ha28 : 28 ≤ a := (hpaired_spec a haR hpa).1
          have hb28 : 28 ≤ b := (hpaired_spec b hbR hpb).1
          simpa [mkBRowZ, ha28, hb28] using hpair_all.2
      have hallow0_f : (browBit (mkBRowZ t.val a) (paired a) ||| browBit (mkBRowZ t.val b) (paired b)).testBit (posS e) = false := by
        rw [Nat.testBit_or, (brow_eq t.val a (paired a)).2.2, (brow_eq t.val b (paired b)).2.2,
          bundleBit_false he_na, bundleBit_false he_nb]; rfl
      have hbu1a : boundV4 (bZ1 t.val a (paired a)) := (hbnd_b a haI (paired a) (fun hp => (hpaired_spec a haR hp).1)).1
      have hbu1b : boundV4 (bZ1 t.val b (paired b)) := (hbnd_b b hbI (paired b) (fun hp => (hpaired_spec b hbR hp).1)).1
      have hbu2a : boundV4 (bZ2 t.val a (paired a)) := (hbnd_b a haI (paired a) (fun hp => (hpaired_spec a haR hp).1)).2
      have hbu2b : boundV4 (bZ2 t.val b (paired b)) := (hbnd_b b hbI (paired b) (fun hp => (hpaired_spec b hbR hp).1)).2
      have hbit_both2 : ∀ (g : ℕ → V4Z) (u v : V4Z) (hg : ∀ i < 179, boundV4 (g i))
          (hu : boundV4 u) (hv : boundV4 v),
          (∀ w, w = e0Z ∨ w = e1Z ∨ w = e2Z ∨ w = e3Z → volZ u v w (g e) = 0) →
          let L := lanesOf ((List.range 179).map g)
          (both2 L.1 L.2.1 L.2.2.1 L.2.2.2 (forbMask []) u v).testBit (posS e) = true := by
        intro g u v hg hu hv hall L
        have b0 := zero_bit_univ g hg hu hv boundV4_e0 [] heI (by simp) (hall e0Z (by simp))
        have b1 := zero_bit_univ g hg hu hv boundV4_e1 [] heI (by simp) (hall e1Z (by simp))
        have b2 := zero_bit_univ g hg hu hv boundV4_e2 [] heI (by simp) (hall e2Z (by simp))
        have b3 := zero_bit_univ g hg hu hv boundV4_e3 [] heI (by simp) (hall e3Z (by simp))
        dsimp only at b0 b1 b2 b3
        simp only [both2, Nat.testBit_and, L, b0, b1, b2, b3]
        rfl
      by_cases hnz : (∃ w : V4Z, volZ (bZ1 t.val a (paired a)) (bZ1 t.val b (paired b)) w (pZ1 t.val e) ≠ 0) ∨
          (∃ w : V4Z, volZ (bZ2 t.val a (paired a)) (bZ2 t.val b (paired b)) w (pZ2 t.val e) ≠ 0)
      · have hmk_eq2 : ∀ (g : ℕ → V4Z) (w : V4Z),
            (∀ m : Fin 4, ∑ r ∈ I, (coordZ (g r) m : ℝ) * linOf (tabOf (tableOfIdx t) r) d = 0) →
            equationZ (if paired a then v4Add (g a) (g (owner a)) else g a)
              (if paired b then v4Add (g b) (g (owner b)) else g b) w (g e)
              (linOf (tabOf (tableOfIdx t) a) d) (linOf (tabOf (tableOfIdx t) b) d) 0
              (linOf (tabOf (tableOfIdx t) e) d) := by
          intro g w hg m
          have hs := hsum_Fe g hg m
          rw [hFeq, sum_union (bundle_disjoint haI hbI hoab (paired a) (paired b)),
            bsum_v4 t haI (hpaired_tied a haR) g m, bsum_v4 t hbI (hpaired_tied b hbR) g m] at hs
          linarith
        have ha0 : linOf (tabOf (tableOfIdx t) a) d = 0 := by
          rcases hnz with ⟨w, hv⟩ | ⟨w, hv⟩
          · exact (independentZ hv (hmk_eq2 (pZ1 t.val) w hann1)).1
          · exact (independentZ hv (hmk_eq2 (pZ2 t.val) w hann2)).1
        exact (mem_filter.mp haF).2 ha0
      · push Not at hnz
        have hm1 : (both2 L1.1 L1.2.1 L1.2.2.1 L1.2.2.2 (forbMask []) (bZ1 t.val a (paired a)) (bZ1 t.val b (paired b))).testBit (posS e) = true :=
          hbit_both2 (pZ1 t.val) _ _ hbnd1 hbu1a hbu1b (fun w _ => hnz.1 w)
        have hm2 : (both2 L2.1 L2.2.1 L2.2.2.1 L2.2.2.2 (forbMask []) (bZ2 t.val a (paired a)) (bZ2 t.val b (paired b))).testBit (posS e) = true :=
          hbit_both2 (pZ2 t.val) _ _ hbnd2 hbu2a hbu2b (fun w _ => hnz.2 w)
        dsimp only [checkPairB2One] at hpair_one
        rw [(brow_eq t.val a (paired a)).1, (brow_eq t.val b (paired b)).1,
          (brow_eq t.val a (paired a)).2.1, (brow_eq t.val b (paired b)).2.1] at hpair_one
        split_ifs at hpair_one with h1' h2'
        · have hc := congrArg (fun n : ℕ => n.testBit (posS e)) (beq_iff_eq.mp h1')
          rw [Nat.testBit_and, hm1, hallow0_f] at hc; cases hc
        · have hc := congrArg (fun n : ℕ => n.testBit (posS e)) (beq_iff_eq.mp h2')
          rw [Nat.testBit_and, Nat.testBit_and, hm1, hm2, hallow0_f] at hc; cases hc
        · have hc := congrArg (fun n : ℕ => n.testBit (posS e)) (beq_iff_eq.mp hpair_one)
          rw [Nat.testBit_and, Nat.testBit_or, Nat.testBit_and, hm1, hm2, hallow0_f] at hc
          simp only [Bool.and_self, Bool.false_or, Bool.true_and] at hc
          obtain ⟨ct, hct_mem, hma, hmua, hmb, hmub, hme⟩ :=
            excMask2_bit certs2 a (paired a) b (paired b) hc
          exact cert2_contra h haF hbF hoab (hpaired_spec a haR) (hpaired_spec b hbR) hFeq
            hma hmua hmb hmub hme (List.all_eq_true.mp hc2 ct hct_mem)
    · -- Size 3
      exfalso
      let fR := reps.orderEmbOfFin h3c
      let a := fR ⟨0, by omega⟩; let b := fR ⟨1, by omega⟩; let c := fR ⟨2, by omega⟩
      have hab : a < b := fR.strictMono (Fin.mk_lt_mk.mpr (by omega))
      have hbc : b < c := fR.strictMono (Fin.mk_lt_mk.mpr (by omega))
      have haR : a ∈ reps := reps.orderEmbOfFin_mem h3c ⟨0, by omega⟩
      have hbR : b ∈ reps := reps.orderEmbOfFin_mem h3c ⟨1, by omega⟩
      have hcR : c ∈ reps := reps.orderEmbOfFin_mem h3c ⟨2, by omega⟩
      have haF : a ∈ F := hreps_sub haR
      have hbF : b ∈ F := hreps_sub hbR
      have hcF : c ∈ F := hreps_sub hcR
      have haI : a < 179 := mem_range.mp (hF_sub haF)
      have hbI : b < 179 := mem_range.mp (hF_sub hbF)
      have hcI : c < 179 := mem_range.mp (hF_sub hcF)
      have hReq : reps = {a, b, c} := by
        refine Eq.symm (eq_of_subset_of_card_le ?_ ?_)
        · simp [insert_subset_iff, haR, hbR, hcR]
        · rw [h3c, card_eq_three.mpr ⟨a, b, c, by omega, by omega, by omega, rfl⟩]
      have hFeq : F = bundle a (paired a) ∪ bundle b (paired b) ∪ bundle c (paired c) := by
        apply Subset.antisymm
        · intro r hr; obtain ⟨i, hiR, hrb⟩ := hcover r hr
          rw [hReq, mem_insert, mem_insert, mem_singleton] at hiR
          rcases hiR with rfl | rfl | rfl
          · exact mem_union_left _ (mem_union_left _ hrb)
          · exact mem_union_left _ (mem_union_right _ hrb)
          · exact mem_union_right _ hrb
        · exact union_subset (union_subset (hbundle_sub_F a haR) (hbundle_sub_F b hbR)) (hbundle_sub_F c hcR)
      have hoab : owner a ≠ owner b := fun eq => (by omega : a ≠ b) (hreps_inj haR hbR eq)
      have hoac : owner a ≠ owner c := fun eq => (by omega : a ≠ c) (hreps_inj haR hcR eq)
      have hobc : owner b ≠ owner c := fun eq => (by omega : b ≠ c) (hreps_inj hbR hcR eq)
      have hmab : (tabMask t.val a &&& tabMask t.val b) ≠ 0 := htouch_mask a haF b hbF
      have hmac : (tabMask t.val a &&& tabMask t.val c) ≠ 0 := htouch_mask a haF c hcF
      have hmbc : (tabMask t.val b &&& tabMask t.val c) ≠ 0 := htouch_mask b hbF c hcF
      have he_na : e ∉ bundle a (paired a) := fun hmem => he_not_F (hFeq ▸ mem_union_left _ (mem_union_left _ hmem))
      have he_nb : e ∉ bundle b (paired b) := fun hmem => he_not_F (hFeq ▸ mem_union_left _ (mem_union_right _ hmem))
      have he_nc : e ∉ bundle c (paired c) := fun hmem => he_not_F (hFeq ▸ mem_union_right _ hmem)
      have hmk_eq3 : ∀ (g : ℕ → V4Z),
          (∀ m : Fin 4, ∑ r ∈ I, (coordZ (g r) m : ℝ) * linOf (tabOf (tableOfIdx t) r) d = 0) →
          equationZ (if paired a then v4Add (g a) (g (owner a)) else g a)
            (if paired b then v4Add (g b) (g (owner b)) else g b)
            (if paired c then v4Add (g c) (g (owner c)) else g c) (g e)
            (linOf (tabOf (tableOfIdx t) a) d) (linOf (tabOf (tableOfIdx t) b) d)
            (linOf (tabOf (tableOfIdx t) c) d) (linOf (tabOf (tableOfIdx t) e) d) := by
        intro g hg m
        have hs := hsum_Fe g hg m
        have hd1 : Disjoint (bundle a (paired a)) (bundle b (paired b)) := bundle_disjoint haI hbI hoab _ _
        have hd2 : Disjoint (bundle a (paired a) ∪ bundle b (paired b)) (bundle c (paired c)) :=
          disjoint_union_left.mpr ⟨bundle_disjoint haI hcI hoac _ _, bundle_disjoint hbI hcI hobc _ _⟩
        rw [hFeq, sum_union hd2, sum_union hd1,
          bsum_v4 t haI (hpaired_tied a haR) g m, bsum_v4 t hbI (hpaired_tied b hbR) g m,
          bsum_v4 t hcI (hpaired_tied c hcR) g m] at hs
        linarith
      by_cases hfff : paired a = false ∧ paired b = false ∧ paired c = false
      · -- Reuse OA04Proof.checkSimdFast!
        obtain ⟨hpa, hpb, hpc⟩ := hfff
        dsimp only [checkSimdFast] at h04
        obtain ⟨_, hallA⟩ := Bool.and_eq_true_iff.mp h04
        set allR : List RowZ := (List.range 179).map (mkRowZ t.val)
        have hpw_allR : allR.Pairwise (fun x y => x.1 < y.1) := by
          dsimp only [allR]; rw [List.pairwise_map]; exact List.pairwise_lt_range
        have hmem_allR : ∀ k, k < 179 → mkRowZ t.val k ∈ allR := fun k hk =>
          List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩
        have hL1_r : lanesOf (allR.map fun row => row.2.2.2.1) = L1 := by
          dsimp only [L1, allR]; rw [List.map_map]; rfl
        have hL2_r : lanesOf (allR.map fun row => row.2.2.2.2.1) = L2 := by
          dsimp only [L2, allR]; rw [List.map_map]; rfl
        have htrip := checkAllA_spec hpw_allR hallA (mkRowZ t.val a) (hmem_allR a haI)
          (mkRowZ t.val b) (hmem_allR b hbI) (mkRowZ t.val c) (hmem_allR c hcI)
          hab hbc hoab.symm hmab hoac.symm hmac hobc.symm hmbc
        rw [hL1_r, hL2_r] at htrip
        have hallow_f : ((bitS a ||| bitS b ||| bitS c).testBit (posS e)) = false := by
          have hea := bundleBit_false he_na
          have heb := bundleBit_false he_nb
          have hec := bundleBit_false he_nc
          simp only [hpa, hpb, hpc, bundleBit, Bool.false_eq_true, ↓reduceIte] at hea heb hec
          rw [Nat.testBit_or, Nat.testBit_or, hea, heb, hec]; rfl
        have hvol_nz : volZ (pZ1 t.val a) (pZ1 t.val b) (pZ1 t.val c) (pZ1 t.val e) ≠ 0 ∨
            volZ (pZ2 t.val a) (pZ2 t.val b) (pZ2 t.val c) (pZ2 t.val e) ≠ 0 := by
          dsimp only [checkTripleZ, mkRowZ] at htrip
          split_ifs at htrip with h1'
          · left; intro hz
            have hbit := zero_bit_univ (pZ1 t.val) hbnd1 (hbnd1 a haI) (hbnd1 b hbI) (hbnd1 c hcI) [] heI (by simp) hz
            have hc := congrArg (fun n : ℕ => n.testBit (posS e)) (beq_iff_eq.mp h1')
            rw [Nat.testBit_and, hbit, hallow_f] at hc; cases hc
          · right; intro hz
            have hbit := zero_bit_univ (pZ2 t.val) hbnd2 (hbnd2 a haI) (hbnd2 b hbI) (hbnd2 c hcI) [] heI (by simp) hz
            have hc := congrArg (fun n : ℕ => n.testBit (posS e)) (beq_iff_eq.mp htrip)
            rw [Nat.testBit_and, hbit, hallow_f] at hc; cases hc
        have ha0 : linOf (tabOf (tableOfIdx t) a) d = 0 := by
          rcases hvol_nz with hv1 | hv2
          · have eq1 := hmk_eq3 (pZ1 t.val) hann1
            simp only [hpa, hpb, hpc, Bool.false_eq_true, ↓reduceIte] at eq1
            exact (independentZ hv1 eq1).1
          · have eq2 := hmk_eq3 (pZ2 t.val) hann2
            simp only [hpa, hpb, hpc, Bool.false_eq_true, ↓reduceIte] at eq2
            exact (independentZ hv2 eq2).1
        exact (mem_filter.mp haF).2 ha0
      · -- At least one of paired a, paired b, paired c is true!
        obtain ⟨lo, hi, hlo, hhi, hsl⟩ := h3 a haI
        dsimp only [checkBundle3Slice] at hsl
        have htrip_all := checkAllB3Slice_spec hpw_allB hsl (mkBRowZ t.val a) (hmem_allB a haI)
          hlo hhi (mkBRowZ t.val b) (hmem_allB b hbI) (mkBRowZ t.val c) (hmem_allB c hcI)
          hab hbc hoab.symm hmab hoac.symm hmac hobc.symm hmbc
        have htrip_one : checkTripleB3One L1.1 L1.2.1 L1.2.2.1 L1.2.2.2 L2.1 L2.2.1 L2.2.2.1 L2.2.2.2
            (forbMask []) certs3 (mkBRowZ t.val a) (paired a) (mkBRowZ t.val b) (paired b)
            (mkBRowZ t.val c) (paired c) = true := by
          simp only [checkTripleB3All, Bool.and_eq_true] at htrip_all
          cases hpa : paired a <;> cases hpb : paired b <;> cases hpc : paired c
          · exact absurd ⟨hpa, hpb, hpc⟩ hfff
          · have hc28 := (hpaired_spec c hcR hpc).1
            simpa [mkBRowZ, hc28] using htrip_all.1.1.1.1.1.1
          · have hb28 := (hpaired_spec b hbR hpb).1
            simpa [mkBRowZ, hb28] using htrip_all.1.1.1.1.1.2
          · have hb28 := (hpaired_spec b hbR hpb).1; have hc28 := (hpaired_spec c hcR hpc).1
            simpa [mkBRowZ, hb28, hc28] using htrip_all.1.1.1.1.2
          · have ha28 := (hpaired_spec a haR hpa).1
            simpa [mkBRowZ, ha28] using htrip_all.1.1.1.2
          · have ha28 := (hpaired_spec a haR hpa).1; have hc28 := (hpaired_spec c hcR hpc).1
            simpa [mkBRowZ, ha28, hc28] using htrip_all.1.1.2
          · have ha28 := (hpaired_spec a haR hpa).1; have hb28 := (hpaired_spec b hbR hpb).1
            simpa [mkBRowZ, ha28, hb28] using htrip_all.1.2
          · have ha28 := (hpaired_spec a haR hpa).1; have hb28 := (hpaired_spec b hbR hpb).1
            have hc28 := (hpaired_spec c hcR hpc).1
            simpa [mkBRowZ, ha28, hb28, hc28] using htrip_all.2
        have hallow0_f : (browBit (mkBRowZ t.val a) (paired a) ||| browBit (mkBRowZ t.val b) (paired b) |||
            browBit (mkBRowZ t.val c) (paired c)).testBit (posS e) = false := by
          rw [Nat.testBit_or, Nat.testBit_or,
            (brow_eq t.val a (paired a)).2.2, (brow_eq t.val b (paired b)).2.2, (brow_eq t.val c (paired c)).2.2,
            bundleBit_false he_na, bundleBit_false he_nb, bundleBit_false he_nc]; rfl
        have hbu1a := (hbnd_b a haI (paired a) (fun hp => (hpaired_spec a haR hp).1)).1
        have hbu1b := (hbnd_b b hbI (paired b) (fun hp => (hpaired_spec b hbR hp).1)).1
        have hbu1c := (hbnd_b c hcI (paired c) (fun hp => (hpaired_spec c hcR hp).1)).1
        have hbu2a := (hbnd_b a haI (paired a) (fun hp => (hpaired_spec a haR hp).1)).2
        have hbu2b := (hbnd_b b hbI (paired b) (fun hp => (hpaired_spec b hbR hp).1)).2
        have hbu2c := (hbnd_b c hcI (paired c) (fun hp => (hpaired_spec c hcR hp).1)).2
        by_cases hnz : volZ (bZ1 t.val a (paired a)) (bZ1 t.val b (paired b)) (bZ1 t.val c (paired c)) (pZ1 t.val e) ≠ 0 ∨
            volZ (bZ2 t.val a (paired a)) (bZ2 t.val b (paired b)) (bZ2 t.val c (paired c)) (pZ2 t.val e) ≠ 0
        · have ha0 : linOf (tabOf (tableOfIdx t) a) d = 0 := by
            rcases hnz with hv1 | hv2
            · exact (independentZ hv1 (hmk_eq3 (pZ1 t.val) hann1)).1
            · exact (independentZ hv2 (hmk_eq3 (pZ2 t.val) hann2)).1
          exact (mem_filter.mp haF).2 ha0
        · push Not at hnz
          have hm1 := zero_bit_univ (pZ1 t.val) hbnd1 hbu1a hbu1b hbu1c [] heI (by simp) hnz.1
          have hm2 := zero_bit_univ (pZ2 t.val) hbnd2 hbu2a hbu2b hbu2c [] heI (by simp) hnz.2
          dsimp only [checkTripleB3One] at htrip_one
          rw [(brow_eq t.val a (paired a)).1, (brow_eq t.val b (paired b)).1, (brow_eq t.val c (paired c)).1,
            (brow_eq t.val a (paired a)).2.1, (brow_eq t.val b (paired b)).2.1, (brow_eq t.val c (paired c)).2.1] at htrip_one
          split_ifs at htrip_one with h1' h2'
          · have hc := congrArg (fun n : ℕ => n.testBit (posS e)) (beq_iff_eq.mp h1')
            rw [Nat.testBit_and, hm1, hallow0_f] at hc; cases hc
          · have hc := congrArg (fun n : ℕ => n.testBit (posS e)) (beq_iff_eq.mp h2')
            rw [Nat.testBit_and, Nat.testBit_and, hm1, hm2, hallow0_f] at hc; cases hc
          · have hc := congrArg (fun n : ℕ => n.testBit (posS e)) (beq_iff_eq.mp htrip_one)
            rw [Nat.testBit_and, Nat.testBit_or, Nat.testBit_and, hm1, hm2, hallow0_f] at hc
            simp only [Bool.and_self, Bool.false_or, Bool.true_and] at hc
            obtain ⟨ct, hct_mem, hma, hmua, hmb, hmub, hmc, hmuc, hme⟩ :=
              excMask3_bit certs3 a (paired a) b (paired b) c (paired c) hc
            exact cert3_contra h haF hbF hcF hoab hoac hobc
              (hpaired_spec a haR) (hpaired_spec b hbR) (hpaired_spec c hcR) hFeq
              hma hmua hmb hmub hmc hmuc hme (List.all_eq_true.mp hc3 ct hct_mem)
  -- Since F = ∅, rankOK_of_tq forces d = 0 on D!
  have hall0 : ∀ i ∈ I.erase e, linOf (tabOf (tableOfIdx t) i) d = 0 := by
    intro i hi
    by_contra hnz
    have hmem : i ∈ F := mem_filter.mpr ⟨hi, hnz⟩
    rw [hF_empty] at hmem
    exact notMem_empty i hmem
  exact rankOK_of_tq i0 i1 i2 e he d hall0

end OA06Proof
