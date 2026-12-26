import Conjectures.TriangleLogSaving.Oa07.Linear
import Conjectures.TriangleLogSaving.Of02.Bucket

namespace OF02Frame
open Finset OA07Frame

def byParent : List (List ℕ) :=
  [
    [0, 29, 79, 80, 81],
    [1, 30, 82, 83, 84],
    [2, 49, 67, 85, 86, 87, 88],
    [3, 39, 89, 90, 91],
    [4, 33, 77, 92, 93, 94, 95, 96],
    [5, 47, 75, 97, 98, 99, 100, 101],
    [6, 34, 53, 102, 103],
    [7, 45, 51, 104, 105, 106, 107],
    [8, 40, 65, 108, 109, 110],
    [9, 57, 111, 112, 113],
    [10, 55, 114, 115, 116, 117],
    [11, 118, 119, 120, 121],
    [12, 32, 42, 61, 69, 122, 123, 124, 125],
    [13, 43, 78, 126, 127, 128, 129],
    [14, 52, 71, 130, 131, 132],
    [15, 48, 66, 133, 134],
    [16, 36, 46, 58, 59, 135, 136],
    [17, 137, 138, 139, 140, 141],
    [18, 38, 63, 73, 76, 142, 143, 144, 145],
    [19, 31, 37, 62, 146, 147],
    [20, 74, 148, 149, 150, 151, 152, 153],
    [21, 56, 60, 154, 155, 156, 157, 158],
    [22, 28, 64, 159, 160, 161, 162],
    [23, 35, 44, 163, 164, 165],
    [24, 72, 166, 167],
    [25, 50, 54, 168, 169, 170],
    [26, 41, 68, 70, 171, 172, 173],
    [27, 174, 175, 176, 177, 178]
  ]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma byParent_mem : ∀ i : Fin 179, i.val ∈ byParent.getD (label i.val) [] := by decide +kernel

def bvec (i : ℕ) (u : Bool) (l : Fin 4) : ℤ :=
  if u then f4 i l + f4 (label i) l else f4 i l

def det2 (a b : Fin 4 → ℤ) (s1 s2 : Fin 4) : ℤ :=
  a s1 * b s2 - a s2 * b s1

def det3 (a b c : Fin 4 → ℤ) (s : Fin 4) : ℤ :=
  match s.val with
  | 0 => a 1 * (b 2 * c 3 - b 3 * c 2) - a 2 * (b 1 * c 3 - b 3 * c 1) + a 3 * (b 1 * c 2 - b 2 * c 1)
  | 1 => a 0 * (b 2 * c 3 - b 3 * c 2) - a 2 * (b 0 * c 3 - b 3 * c 0) + a 3 * (b 0 * c 2 - b 2 * c 0)
  | 2 => a 0 * (b 1 * c 3 - b 3 * c 1) - a 1 * (b 0 * c 3 - b 3 * c 0) + a 3 * (b 0 * c 1 - b 1 * c 0)
  | _ => a 0 * (b 1 * c 2 - b 2 * c 1) - a 1 * (b 0 * c 2 - b 2 * c 0) + a 2 * (b 0 * c 1 - b 1 * c 0)

def optBools (i : ℕ) : List Bool := if i < 28 then [false] else [false, true]

def tripleOK (i : ℕ) (ui : Bool) (j : ℕ) (uj : Bool) (k : ℕ) (uk : Bool) : Bool :=
  let a := bvec i ui
  let b := bvec j uj
  let c := bvec k uk
  (det3 a b c 0 != 0) || (det3 a b c 1 != 0) || (det3 a b c 2 != 0) || (det3 a b c 3 != 0) ||
  (i == 86 && ui == false && k == 177 && uk == false && det2 a b 0 1 != 0)

def checkP (p : ℕ) : Bool :=
  ((List.range 28).filter fun q => decide (p < q) && (rb p &&& rb q != 0)).all fun q =>
    ((List.range 28).filter fun r =>
      decide (q < r) && (rb p &&& rb r != 0) && (rb q &&& rb r != 0)).all fun r =>
      (byParent.getD p []).all fun i =>
        ((byParent.getD q []).filter fun j => rb i &&& rb j != 0).all fun j =>
          ((byParent.getD r []).filter fun k =>
            (rb i &&& rb k != 0) && (rb j &&& rb k != 0)).all fun k =>
            (optBools i).all fun ui => (optBools j).all fun uj => (optBools k).all fun uk =>
              tripleOK i ui j uj k uk

set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
lemma checkP0 : ∀ z : Fin 7, checkP (0 + z.val) = true := by decide +kernel

set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
lemma checkP1 : ∀ z : Fin 7, checkP (7 + z.val) = true := by decide +kernel

set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
lemma checkP2 : ∀ z : Fin 7, checkP (14 + z.val) = true := by decide +kernel

set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
lemma checkP3 : ∀ z : Fin 7, checkP (21 + z.val) = true := by decide +kernel

lemma checkP_all {p : ℕ} (hp : p < 28) : checkP p = true := by
  by_cases h0 : p < 7
  · simpa using checkP0 ⟨p, h0⟩
  by_cases h1 : p < 14
  · have h := checkP1 ⟨p - 7, by omega⟩; rwa [show 7 + (p - 7) = p by omega] at h
  by_cases h2 : p < 21
  · have h := checkP2 ⟨p - 14, by omega⟩; rwa [show 14 + (p - 14) = p by omega] at h
  have h := checkP3 ⟨p - 21, by omega⟩; rwa [show 21 + (p - 21) = p by omega] at h

lemma f4_177_eq : ∀ l : Fin 4, f4 177 l = 2 * f4 86 l := by decide +kernel

lemma indep3_aux {a1 a2 a3 b1 b2 b3 c1 c2 c3 x y z : ℝ}
    (e1 : a1 * x + b1 * y + c1 * z = 0)
    (e2 : a2 * x + b2 * y + c2 * z = 0)
    (e3 : a3 * x + b3 * y + c3 * z = 0)
    (hd : a1 * (b2 * c3 - b3 * c2) - a2 * (b1 * c3 - b3 * c1) + a3 * (b1 * c2 - b2 * c1) ≠ 0) :
    x = 0 ∧ y = 0 ∧ z = 0 := by
  have hx : (a1 * (b2 * c3 - b3 * c2) - a2 * (b1 * c3 - b3 * c1) + a3 * (b1 * c2 - b2 * c1)) * x = 0 := by
    linear_combination (b2 * c3 - b3 * c2) * e1 - (b1 * c3 - b3 * c1) * e2 + (b1 * c2 - b2 * c1) * e3
  have hy : (a1 * (b2 * c3 - b3 * c2) - a2 * (b1 * c3 - b3 * c1) + a3 * (b1 * c2 - b2 * c1)) * y = 0 := by
    linear_combination -(a2 * c3 - a3 * c2) * e1 + (a1 * c3 - a3 * c1) * e2 - (a1 * c2 - a2 * c1) * e3
  have hz : (a1 * (b2 * c3 - b3 * c2) - a2 * (b1 * c3 - b3 * c1) + a3 * (b1 * c2 - b2 * c1)) * z = 0 := by
    linear_combination (a2 * b3 - a3 * b2) * e1 - (a1 * b3 - a3 * b1) * e2 + (a1 * b2 - a2 * b1) * e3
  exact ⟨(mul_eq_zero.mp hx).resolve_left hd,
    (mul_eq_zero.mp hy).resolve_left hd,
    (mul_eq_zero.mp hz).resolve_left hd⟩

lemma indep3 {a b c : Fin 4 → ℤ} {x y z : ℝ}
    (h0 : ∀ l : Fin 4, (a l : ℝ) * x + (b l : ℝ) * y + (c l : ℝ) * z = 0)
    {s : Fin 4} (hd : det3 a b c s ≠ 0) : x = 0 ∧ y = 0 ∧ z = 0 := by
  have hdr : (det3 a b c s : ℝ) ≠ 0 := by exact_mod_cast hd
  fin_cases s
  · refine indep3_aux (h0 1) (h0 2) (h0 3) ?_
    simpa [det3] using hdr
  · refine indep3_aux (h0 0) (h0 2) (h0 3) ?_
    simpa [det3] using hdr
  · refine indep3_aux (h0 0) (h0 1) (h0 3) ?_
    simpa [det3] using hdr
  · refine indep3_aux (h0 0) (h0 1) (h0 2) ?_
    simpa [det3] using hdr

lemma dep86_177 {b : Fin 4 → ℤ} {x y z : ℝ}
    (h0 : ∀ l : Fin 4, (bvec 86 false l : ℝ) * x + (b l : ℝ) * y + (bvec 177 false l : ℝ) * z = 0)
    (hd : det2 (bvec 86 false) b 0 1 ≠ 0) : x + 2 * z = 0 ∧ y = 0 := by
  have e0 : (bvec 86 false 0 : ℝ) * (x + 2 * z) + (b 0 : ℝ) * y = 0 := by
    have h := h0 0
    have h177 : (bvec 177 false 0 : ℝ) = 2 * (bvec 86 false 0 : ℝ) := by
      simp only [bvec, Bool.false_eq_true, ↓reduceIte]
      exact_mod_cast f4_177_eq 0
    rw [h177] at h; linarith
  have e1 : (bvec 86 false 1 : ℝ) * (x + 2 * z) + (b 1 : ℝ) * y = 0 := by
    have h := h0 1
    have h177 : (bvec 177 false 1 : ℝ) = 2 * (bvec 86 false 1 : ℝ) := by
      simp only [bvec, Bool.false_eq_true, ↓reduceIte]
      exact_mod_cast f4_177_eq 1
    rw [h177] at h; linarith
  have hdr : (bvec 86 false 0 : ℝ) * (b 1 : ℝ) - (bvec 86 false 1 : ℝ) * (b 0 : ℝ) ≠ 0 := by
    have : (det2 (bvec 86 false) b 0 1 : ℝ) ≠ 0 := by exact_mod_cast hd
    simpa [det2] using this
  have hxz : ((bvec 86 false 0 : ℝ) * (b 1 : ℝ) - (bvec 86 false 1 : ℝ) * (b 0 : ℝ)) * (x + 2 * z) = 0 := by
    linear_combination (b 1 : ℝ) * e0 - (b 0 : ℝ) * e1
  have hy : ((bvec 86 false 0 : ℝ) * (b 1 : ℝ) - (bvec 86 false 1 : ℝ) * (b 0 : ℝ)) * y = 0 := by
    linear_combination -(bvec 86 false 1 : ℝ) * e0 + (bvec 86 false 0 : ℝ) * e1
  exact ⟨(mul_eq_zero.mp hxz).resolve_left hdr, (mul_eq_zero.mp hy).resolve_left hdr⟩

-- Bundled representatives for pairwise-touching active set
def reps (A : Finset ℕ) : Finset ℕ :=
  A.filter fun i => ∀ j ∈ A, label j = label i → j ≤ i

lemma rep_fam {A : Finset ℕ} (sub : A ⊆ I) (pairs : ∀ i ∈ A, ∀ j ∈ A, touch i j) :
    Family (reps A) := by
  have h : reps A ⊆ A := filter_subset _ _
  refine ⟨h.trans sub, fun i hi j hj => pairs i (h hi) j (h hj), ?_⟩
  intro i hi j hj eq
  obtain ⟨ai, bi⟩ := mem_filter.mp hi
  obtain ⟨aj, bj⟩ := mem_filter.mp hj
  exact le_antisymm (bj i ai eq) (bi j aj eq.symm)

def paired (A : Finset ℕ) (i : ℕ) : Bool :=
  decide (i ∈ A ∧ 28 ≤ i ∧ label i ∈ A)

def bundle (i : ℕ) (u : Bool) : Finset ℕ :=
  if u then {i, label i} else {i}

lemma bundle_sub {i : ℕ} (hi : i ∈ I) (u : Bool) : bundle i u ⊆ I := by
  cases u <;> simp [bundle, insert_subset_iff, hi, parent_in i]

lemma bundle_group {i r : ℕ} {u : Bool} (hr : r ∈ bundle i u) : label r = label i := by
  cases u <;> simp only [bundle, Bool.false_eq_true, ↓reduceIte, mem_insert, mem_singleton] at hr
  · rw [hr]
  · rcases hr with rfl | rfl
    · rfl
    · exact label_id i

lemma bundle_disj {i j : ℕ} (h : label i ≠ label j) (u v : Bool) :
    Disjoint (bundle i u) (bundle j v) :=
  disjoint_left.mpr fun _ ha hb => h ((bundle_group ha).symm.trans (bundle_group hb))

lemma bundle_cover {A : Finset ℕ} (sub : A ⊆ I) (pairs : ∀ i ∈ A, ∀ j ∈ A, touch i j)
    {r : ℕ} (hr : r ∈ A) : ∃ i ∈ reps A, r ∈ bundle i (paired A i) := by
  let S := A.filter fun j => label j = label r
  have hSne : S.Nonempty := ⟨r, mem_filter.mpr ⟨hr, rfl⟩⟩
  let i := S.max' hSne
  have hiS : i ∈ S := max'_mem S hSne
  obtain ⟨hiA, hil⟩ := mem_filter.mp hiS
  have hiRep : i ∈ reps A := by
    refine mem_filter.mpr ⟨hiA, fun j hj hjl => ?_⟩
    exact le_max' S j (mem_filter.mpr ⟨hj, hjl.trans hil⟩)
  refine ⟨i, hiRep, ?_⟩
  have hrle : r ≤ i := le_max' S r (mem_filter.mpr ⟨hr, rfl⟩)
  rcases hrle.eq_or_lt with heq | hrlt
  · rw [heq]; unfold bundle; split <;> simp
  · have hri : r < 179 := mem_range.mp (sub hr)
    have hii : i < 179 := mem_range.mp (sub hiA)
    have htouch : rb r &&& rb i ≠ 0 := touched (sub hr) (sub hiA) (pairs r hr i hiA)
    have hr28 : r < 28 := by
      by_contra hge
      push Not at hge
      have hi28 : 28 ≤ i := by omega
      have heq := brothers ⟨r, hri⟩ ⟨i, hii⟩ hge hi28 hil.symm htouch
      have : r = i := congrArg Fin.val heq
      omega
    have hlab : label i = r := by rw [hil, low hr28]
    have hi28 : 28 ≤ i := by
      by_contra hlt
      push Not at hlt
      have : label i = i := low hlt
      omega
    have hp : paired A i = true := decide_eq_true ⟨hiA, hi28, hlab ▸ hr⟩
    rw [hp]; simp [bundle, hlab]

lemma bundle_weight {i : ℕ} {u : Bool} (hu : u = true → 28 ≤ i) (l : Fin 4) :
    ∑ r ∈ bundle i u, (f4 r l : ℝ) = (bvec i u l : ℝ) := by
  cases u
  · simp [bundle, bvec]
  · have h28 : 28 ≤ i := hu rfl
    have hne : i ≠ label i := by have := label_lt i; omega
    simp only [bundle, bvec, ↓reduceIte, sum_pair hne]
    push_cast; rfl

noncomputable section
open scoped Classical
variable {m d : ℕ → ℝ}

lemma tied_sub (h : Scene m d) {a b : ℕ} (sub : R a ⊆ R b)
    (ha : Half m (R a)) (hb : Half m (R b)) : score d b = score d a := by
  have eq : (∑ x ∈ R a, d x) = ∑ x ∈ R b, d x := by
    apply sum_subset sub
    intro x hx hn
    by_contra hh
    have hl := h.incl (mem_filter.mpr ⟨inside b hx, hh⟩)
    exact hn (((bind h (inside a) (inside b) ha hb hl).2 sub).resolve_left (not_not.mpr hx))
  rw [score, score, eq]

lemma bconst (h : Scene m d) {i r : ℕ} (hr : r ∈ bundle i (paired (active d) i)) :
    score d r = score d i := by
  cases hp : paired (active d) i
  · rw [hp] at hr
    simp only [bundle, Bool.false_eq_true, ↓reduceIte, mem_singleton] at hr
    rw [hr]
  · rw [hp] at hr
    have hcond : i ∈ active d ∧ 28 ≤ i ∧ label i ∈ active d := of_decide_eq_true hp
    simp only [bundle, ↓reduceIte, mem_insert, mem_singleton] at hr
    rcases hr with rfl | rfl
    · rfl
    · exact tied_sub h (fun _ hx => par hx) (h.bal i hcond.1) (h.bal _ hcond.2.2)

lemma bsum (h : Scene m d) (i : ℕ) (l : Fin 4) :
    ∑ r ∈ bundle i (paired (active d) i), (f4 r l : ℝ) * score d r =
    (bvec i (paired (active d) i) l : ℝ) * score d i := by
  have hu : paired (active d) i = true → 28 ≤ i := fun hp => (of_decide_eq_true hp).2.1
  rw [← bundle_weight hu l, sum_mul]
  exact sum_congr rfl fun r hr => by rw [bconst h hr]

lemma clique_classify (h : Scene m d)
    (htouch : ∀ i ∈ active d, ∀ j ∈ active d, touch i j) :
    (∀ a ∈ I, a ≠ 86 → a ≠ 177 → score d a = 0) ∧ score d 86 + 2 * score d 177 = 0 := by
  have hsubA : active d ⊆ I := filter_subset _ _
  have hrf : Family (reps (active d)) := rep_fam hsubA htouch
  obtain ⟨W, hrepW, hWfam, hW3⟩ := hrf.fill
  obtain ⟨i, hiW, j, hjW, k, hkW, hij, hjk, hWeq⟩ := hWfam.triangle hW3
  have hiI : i ∈ I := hWfam.rows hiW
  have hjI : j ∈ I := hWfam.rows hjW
  have hkI : k ∈ I := hWfam.rows hkW
  let ui := paired (active d) i
  let uj := paired (active d) j
  let uk := paired (active d) k
  have hBsub : W.biUnion (fun a => bundle a (paired (active d) a)) ⊆ I :=
    biUnion_subset.mpr fun a ha => bundle_sub (hWfam.rows ha) _
  have hActSub : active d ⊆ W.biUnion (fun a => bundle a (paired (active d) a)) := by
    intro r hr
    obtain ⟨a, haRep, hrB⟩ := bundle_cover hsubA htouch hr
    exact mem_biUnion.mpr ⟨a, hrepW haRep, hrB⟩
  have hlin : ∀ l : Fin 4,
      (bvec i ui l : ℝ) * score d i + (bvec j uj l : ℝ) * score d j +
      (bvec k uk l : ℝ) * score d k = 0 := by
    intro l
    have h0 := annihilate4 d l
    have h1 : ∑ r ∈ I, (f4 r l : ℝ) * score d r =
        ∑ r ∈ W.biUnion (fun a => bundle a (paired (active d) a)), (f4 r l : ℝ) * score d r := by
      symm
      apply sum_subset hBsub
      intro r hrI hrNot
      have hrNA : r ∉ active d := fun hrA => hrNot (hActSub hrA)
      have hsc0 : score d r = 0 := by
        by_contra hnz
        exact hrNA (mem_filter.mpr ⟨hrI, hnz⟩)
      rw [hsc0, mul_zero]
    rw [h1] at h0
    have hpw : (W : Set ℕ).PairwiseDisjoint (fun a => bundle a (paired (active d) a)) := by
      intro a ha b hb hab
      exact bundle_disj (fun heq => hab (hWfam.sep ha hb heq)) _ _
    rw [sum_biUnion hpw] at h0
    have hne1 : i ≠ j := fun he => hij.ne (congrArg label he)
    have hne2 : i ≠ k := fun he => (hij.trans hjk).ne (congrArg label he)
    have hne3 : j ≠ k := fun he => hjk.ne (congrArg label he)
    rw [hWeq, sum_insert (by simp [hne1, hne2]), sum_insert (by simp [hne3]), sum_singleton] at h0
    rw [bsum h i l, bsum h j l, bsum h k l] at h0
    linarith
  have hok : tripleOK i ui j uj k uk = true := by
    have hp := checkP_all (label_lt i)
    have hq_mem : label j ∈ (List.range 28).filter (fun q => decide (label i < q) && (rb (label i) &&& rb q != 0)) := by
      refine List.mem_filter.mpr ⟨List.mem_range.mpr (label_lt j), ?_⟩
      simp [hij, bne_iff_ne, meeting (hWfam.hits i hiW j hjW)]
    have h1 := List.all_eq_true.mp hp (label j) hq_mem
    have hr_mem : label k ∈ (List.range 28).filter (fun r =>
        decide (label j < r) && (rb (label i) &&& rb r != 0) && (rb (label j) &&& rb r != 0)) := by
      refine List.mem_filter.mpr ⟨List.mem_range.mpr (label_lt k), ?_⟩
      simp [hjk, bne_iff_ne, meeting (hWfam.hits i hiW k hkW), meeting (hWfam.hits j hjW k hkW)]
    have h2 := List.all_eq_true.mp h1 (label k) hr_mem
    have h3 := List.all_eq_true.mp h2 i (byParent_mem ⟨i, mem_range.mp hiI⟩)
    have hj_mem : j ∈ (byParent.getD (label j) []).filter (fun j' => rb i &&& rb j' != 0) := by
      refine List.mem_filter.mpr ⟨byParent_mem ⟨j, mem_range.mp hjI⟩, ?_⟩
      simp [bne_iff_ne, touched hiI hjI (hWfam.hits i hiW j hjW)]
    have h4 := List.all_eq_true.mp h3 j hj_mem
    have hk_mem : k ∈ (byParent.getD (label k) []).filter (fun k' =>
        (rb i &&& rb k' != 0) && (rb j &&& rb k' != 0)) := by
      refine List.mem_filter.mpr ⟨byParent_mem ⟨k, mem_range.mp hkI⟩, ?_⟩
      simp [bne_iff_ne, touched hiI hkI (hWfam.hits i hiW k hkW),
        touched hjI hkI (hWfam.hits j hjW k hkW)]
    have h5 := List.all_eq_true.mp h4 k hk_mem
    have hopt : ∀ a, paired (active d) a ∈ optBools a := by
      intro a
      unfold optBools
      split
      · next ha =>
        have hpf : paired (active d) a = false := by
          unfold paired; simp [show ¬ (28 ≤ a) by omega]
        simp [hpf]
      · cases paired (active d) a <;> simp
    exact List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp h5 ui (hopt i)) uj (hopt j)) uk (hopt k)
  unfold tripleOK at hok
  simp only [Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hok
  have all_zero : score d i = 0 → score d j = 0 → score d k = 0 →
      (∀ a ∈ I, a ≠ 86 → a ≠ 177 → score d a = 0) ∧ score d 86 + 2 * score d 177 = 0 := by
    intro hi0 hj0 hk0
    have hall : ∀ a ∈ I, score d a = 0 := by
      intro a haI
      by_contra hnz
      have haA : a ∈ active d := mem_filter.mpr ⟨haI, hnz⟩
      obtain ⟨r, hrW, har⟩ := mem_biUnion.mp (hActSub haA)
      have hsr : score d a = score d r := bconst h har
      rw [hWeq] at hrW
      simp only [mem_insert, mem_singleton] at hrW
      rcases hrW with rfl | rfl | rfl <;> exact hnz (hsr.trans ‹_›)
    exact ⟨fun a ha _ _ => hall a ha, by rw [hall 86 (by decide), hall 177 (by decide)]; ring⟩
  rcases hok with (((hd0 | hd1) | hd2) | hd3) | ⟨⟨⟨⟨hi86, hui⟩, hk177⟩, huk⟩, hdet2⟩
  · obtain ⟨h1, h2, h3⟩ := indep3 hlin (s := 0) hd0; exact all_zero h1 h2 h3
  · obtain ⟨h1, h2, h3⟩ := indep3 hlin (s := 1) hd1; exact all_zero h1 h2 h3
  · obtain ⟨h1, h2, h3⟩ := indep3 hlin (s := 2) hd2; exact all_zero h1 h2 h3
  · obtain ⟨h1, h2, h3⟩ := indep3 hlin (s := 3) hd3; exact all_zero h1 h2 h3
  · subst hi86; subst hk177
    have hlin' : ∀ l : Fin 4, (bvec 86 false l : ℝ) * score d 86 +
        (bvec j uj l : ℝ) * score d j + (bvec 177 false l : ℝ) * score d 177 = 0 := by
      intro l; simpa [hui, huk] using hlin l
    have hdet2' : det2 (bvec 86 false) (bvec j uj) 0 1 ≠ 0 := by simpa [hui] using hdet2
    obtain ⟨h86_177, hj0⟩ := dep86_177 hlin' hdet2'
    refine ⟨fun a haI ha86 ha177 => ?_, h86_177⟩
    by_contra hnz
    have haA : a ∈ active d := mem_filter.mpr ⟨haI, hnz⟩
    obtain ⟨r, hrW, har⟩ := mem_biUnion.mp (hActSub haA)
    rw [hWeq] at hrW
    simp only [mem_insert, mem_singleton] at hrW
    rcases hrW with rfl | rfl | rfl
    · change a ∈ bundle 86 ui at har
      rw [hui] at har; simp [bundle] at har; exact ha86 har
    · exact hnz ((bconst h har).trans hj0)
    · change a ∈ bundle 177 uk at har
      rw [huk] at har; simp [bundle] at har; exact ha177 har

lemma scene_classify (h : Scene m d) :
    (∀ a ∈ I, a ≠ 86 → a ≠ 177 → score d a = 0) ∧ score d 86 + 2 * score d 177 = 0 := by
  by_cases htouch : ∀ i ∈ active d, ∀ j ∈ active d, touch i j
  · exact clique_classify h htouch
  · push Not at htouch
    obtain ⟨i, hi, j, hj, hno⟩ := htouch
    have hd : Disjoint (R i) (R j) := not_not.mp hno
    have hsub := full h (inside i) (inside j) (h.bal i hi) (h.bal j hj) hd
    have hsubP : live m ⊆ R (label i) ∪ R (label j) :=
      hsub.trans (union_subset_union (fun _ hx => par hx) (fun _ hx => par hx))
    have hd0 := recover_bucket h (label_lt i) (label_lt j) hsubP
    have hsc0 : ∀ a ∈ I, score d a = 0 := by
      intro a _
      unfold score
      rw [sum_eq_zero (fun x hx => hd0 x hx), sum_eq_zero (fun x hx => hd0 x (inside a hx))]
      ring
    exact ⟨fun a ha _ _ => hsc0 a ha, by rw [hsc0 86 (by decide), hsc0 177 (by decide)]; ring⟩

end

-- The unique nullspace vector d0 of M[I \ {86, 177}]
def d0L : List ℤ :=
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 4, -4, -4, 0, 0, 0, 0, 0, 0, -2, 2, 2, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, 0, 1,
   1, -3, 0, 1, 0, -1, -2, 1, -1, 1, -1, 2, -3, 1, -1, -1, 0, 0, -1, 0,
   1, 1, -1, 1, -3, -1, 3, -3, 3, 1, -1, 9, 1, -1, 1, 1, 5, -1, -1, -1,
   -1, -3, -5, 4, -1, -1, -1, 3, 1, 0, -3, 3, -1, 7, -5, -1, 0, 3, 1, 5,
   2, -3, 1, -1, -3, -1, 2, 1, 1, -3, 1, -3, -3, -3, -1, 1, -1, 1, 1, 0,
   1, 1, 4, -3, 5, -1, -3, -5, 3, -1, 1]

def d0 (x : ℕ) : ℤ := d0L.getD x 0

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma d0_sum : (∑ x ∈ D, d0 x) = 0 := by decide +kernel

set_option maxHeartbeats 120000000 in
set_option maxRecDepth 16384 in
lemma d0_rows : ∀ i : Fin 179,
    (∑ x ∈ D, d0 x) - 2 * (∑ x ∈ (rows i.val).toFinset, d0 x) =
    if i.val = 86 then 8 else if i.val = 177 then -4 else 0 := by decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma d0_abs : ∀ x : Fin 171, |d0 x.val| ≤ 9 := by decide +kernel

lemma d0_score (i : ℕ) (hi : i ∈ I) :
    score (fun x => (d0 x : ℝ)) i = if i = 86 then 8 else if i = 177 then -4 else 0 := by
  have hi' : i < 179 := mem_range.mp hi
  unfold score
  rw [← tab hi]
  have h := d0_rows ⟨i, hi'⟩
  have hr : ((∑ x ∈ D, d0 x : ℤ) : ℝ) - 2 * ((∑ x ∈ (rows i).toFinset, d0 x : ℤ) : ℝ) =
      ((if i = 86 then (8 : ℤ) else if i = 177 then -4 else 0 : ℤ) : ℝ) := by
    exact_mod_cast h
  simp only [Int.cast_sum] at hr
  rw [hr]
  split <;> norm_num

lemma d0_49 : d0 49 = 0 := by decide
lemma d0_88 : d0 88 = -1 := by decide
lemma d0_92 : d0 92 = -3 := by decide
lemma d0_111 : d0 111 = 9 := by decide
lemma d0_143 : d0 143 = -1 := by decide
lemma d0_44 : d0 44 = 4 := by decide
lemma d0_45 : d0 45 = -4 := by decide
lemma d0_46 : d0 46 = -4 := by decide

lemma R86_eq : R 86 = {49, 88, 92} := by
  rw [← tab (by decide : 86 ∈ I)]; decide +kernel

lemma R177_eq : R 177 = {74, 92, 111, 129, 143, 163} := by
  rw [← tab (by decide : 177 ∈ I)]; decide +kernel

noncomputable section
open scoped Classical

theorem classify_collision {w v : ℕ → ℝ}
    (hw : ∀ x ∈ D, 0 ≤ w x) (hv : ∀ x ∈ D, 0 ≤ v x)
    (hc : 3 ≤ (live w).card)
    (hne : ¬ ∀ x ∈ D, w x = v x)
    (he : ∀ i ∈ I, score w i ^ 2 = score v i ^ 2) :
    Half (w + v) (R 86) ∧ Half (w + v) (R 177) ∧
    ∃ c : ℝ, c ≠ 0 ∧ ∀ x ∈ D, w x - v x = c * (d0 x : ℝ) := by
  have hsc : Scene (w + v) (w - v) := make_scene hw hv hc he
  obtain ⟨hother, hrel⟩ := scene_classify hsc
  let c : ℝ := -(score (w - v) 177) / 4
  let r : ℕ → ℝ := fun x => (w x - v x) - c * (d0 x : ℝ)
  have hr_sc : ∀ i ∈ I, score r i = 0 := by
    intro i hi
    have hsplit : score r i = score (w - v) i - c * score (fun x => (d0 x : ℝ)) i := by
      simp only [score, r, Pi.sub_apply, sum_sub_distrib, ← mul_sum]
      ring
    rw [hsplit, d0_score i hi]
    by_cases h86 : i = 86
    · subst h86; simp only [↓reduceIte, c]; linarith
    · by_cases h177 : i = 177
      · subst h177; simp only [h86, ↓reduceIte, c]; linarith
      · simp only [h86, h177, ↓reduceIte, mul_zero, sub_zero]
        exact hother i hi h86 h177
  have hr0 : ∀ x ∈ D, r x = 0 := from_zero r hr_sc
  have hdiff : ∀ x ∈ D, w x - v x = c * (d0 x : ℝ) := fun x hx => sub_eq_zero.mp (hr0 x hx)
  have hc_ne : c ≠ 0 := by
    intro hc0
    apply hne
    intro x hx
    have := hdiff x hx
    rw [hc0, zero_mul] at this
    exact sub_eq_zero.mp this
  have h177_nz : score (w - v) 177 ≠ 0 := by
    intro h0
    apply hc_ne
    simp [c, h0]
  have h86_nz : score (w - v) 86 ≠ 0 := by
    intro h0
    apply h177_nz
    linarith
  have hHalf86 : Half (w + v) (R 86) :=
    hsc.bal 86 (mem_filter.mpr ⟨by decide, h86_nz⟩)
  have hHalf177 : Half (w + v) (R 177) :=
    hsc.bal 177 (mem_filter.mpr ⟨by decide, h177_nz⟩)
  exact ⟨hHalf86, hHalf177, c, hc_ne, hdiff⟩

end

end OF02Frame
