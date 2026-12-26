import Mathlib
namespace HC
open Finset

structure SystemData where
  I : ℕ → Finset ℕ
  w : ℕ → ℕ → ℝ
  K : ℕ → ℕ → ℕ → ℝ
  w0 : ∀ s, (∀ i ∈ I s, 0 ≤ w s i) ∧ (∑ i ∈ I s, w s i) = 1
  k0 : ∀ s, ∀ i ∈ I s, ∀ j ∈ I s, 0 ≤ K s i j ∧ K s i j = K s j i
  ps : ∀ s, ∀ u : ℕ → ℝ, 0 ≤ ∑ i ∈ I s, ∑ j ∈ I s, u i * K s i j * u j

namespace SystemData
variable (d : SystemData)
noncomputable def row (s : ℕ) (A : Finset ℕ) (i : ℕ) := ∑ j ∈ A, d.w s j * d.K s i j
noncomputable def E (s : ℕ) (A B : Finset ℕ) := ∑ i ∈ A, d.w s i * d.row s B i
noncomputable def mass (s : ℕ) (A : Finset ℕ) := ∑ i ∈ A, d.w s i
def UI (R : ℕ → ℕ → ℝ) := ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, 0 < B ∧ ∀ s,
    (∑ i ∈ d.I s, if B < R s i then d.w s i * R s i else 0) ≤ ε
def Good (A : ℕ → Finset ℕ) := ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, 0 < B ∧
    ∀ s, ∀ X ⊆ A s, d.E s X X ≤ ε + B * d.mass s X

variable {s : ℕ} {A B : Finset ℕ}
lemma row0 (hA : A ⊆ d.I s) {i} (hi : i ∈ d.I s) : 0 ≤ d.row s A i :=
  sum_nonneg fun j hj => mul_nonneg ((d.w0 s).1 j (hA hj)) (d.k0 s i hi j (hA hj)).1

lemma row_mono (h : A ⊆ B) (hB : B ⊆ d.I s) {i} (hi : i ∈ d.I s) :
    d.row s A i ≤ d.row s B i :=
  sum_le_sum_of_subset_of_nonneg h fun j hj _ =>
    mul_nonneg ((d.w0 s).1 j (hB hj)) (d.k0 s i hi j (hB hj)).1

lemma mass0 (h : A ⊆ d.I s) : 0 ≤ d.mass s A := sum_nonneg fun i hi => (d.w0 s).1 i (h hi)
lemma mass_mono (h : A ⊆ B) (hB : B ⊆ d.I s) : d.mass s A ≤ d.mass s B :=
  sum_le_sum_of_subset_of_nonneg h fun i hi _ => (d.w0 s).1 i (hB hi)

lemma E_mono (h : A ⊆ B) (hB : B ⊆ d.I s) : d.E s A A ≤ d.E s B B := by
  refine le_trans (b := d.E s A B) ?_ ?_
  · exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
      (d.row_mono h hB (hB (h hi))) ((d.w0 s).1 i (hB (h hi)))
  · exact sum_le_sum_of_subset_of_nonneg h fun i hi _ =>
      mul_nonneg ((d.w0 s).1 i (hB hi)) (d.row0 hB (hB hi))

lemma E_eq (A B : Finset ℕ) (s : ℕ) : d.E s A B =
    ∑ i ∈ A, ∑ j ∈ B, d.w s i * d.w s j * d.K s i j := by
  simp only [E, row, mul_sum,mul_assoc]

lemma swap (hA : A ⊆ d.I s) (hB : B ⊆ d.I s) : d.E s A B = d.E s B A := by
  rw [E_eq,E_eq,sum_comm]
  exact sum_congr rfl fun j hj => sum_congr rfl fun i hi => by
    rw [(d.k0 s i (hA hi) j (hB hj)).2, mul_comm (d.w s i)]

lemma quadratic (hA : A ⊆ d.I s) (hB : B ⊆ d.I s) (u : ℝ) :
    2*u*d.E s A B ≤ d.E s A A + u^2*d.E s B B := by
  let f (X : Finset ℕ) (i : ℕ) := if i ∈ X then d.w s i else 0
  have hc (X Y : Finset ℕ) (hX : X ⊆ d.I s) (hY : Y ⊆ d.I s) :
      (∑ i ∈ d.I s, ∑ j ∈ d.I s, f X i * d.K s i j * f Y j) = d.E s X Y := by
    unfold f
    simp only [mul_ite, ite_mul, zero_mul, mul_zero, ← sum_filter, filter_mem_eq_inter,
      inter_eq_right.mpr hY]
    have hx : (∑ i ∈ d.I s, ∑ j ∈ Y.filter (fun _ => i ∈ X), d.w s i * d.K s i j * d.w s j) =
        ∑ i ∈ d.I s, if i ∈ X then (∑ j ∈ Y, d.w s i * d.K s i j * d.w s j) else 0 := by
      refine sum_congr rfl fun i _ => ?_
      by_cases h : i ∈ X <;> simp [h]
    rw [hx, ← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hX,E_eq]
    apply sum_congr rfl
    intro i _
    exact sum_congr rfl fun j _ => by ring
  have p := d.ps s (fun i => f A i - u*f B i)
  simp only [show ∀ a b c e k : ℝ, (a-u*b)*k*(c-u*e) =
    a*k*c - u*(a*k*e) - u*(b*k*c) + u^2*(b*k*e) from fun _ _ _ _ _ => by ring,
    sum_add_distrib,sum_sub_distrib,← mul_sum] at p
  rw [hc A A hA hA,hc A B hA hB,hc B A hB hA,hc B B hB hB,d.swap hB hA] at p
  linarith

lemma divide (hA : A ⊆ d.I s) (hB : B ⊆ d.I s) (h : Disjoint A B) :
    d.E s (A ∪ B) (A ∪ B) ≤ 2*d.E s A A + 2*d.E s B B := by
  have hq := d.quadratic hA hB 1
  have h' := d.swap hB hA
  simp only [E_eq,sum_union h,sum_add_distrib] at *
  linarith

lemma UI_piece {R : ℕ → ℕ → ℝ} (h : d.UI R) {ε : ℝ} (he : 0 < ε) :
    ∃ b : ℝ, 0 < b ∧ ∀ s, ∀ X ⊆ d.I s, ∑ i ∈ X, d.w s i * R s i ≤ ε + b*d.mass s X := by
  obtain ⟨b,hb,hR⟩ := h ε he
  refine ⟨b,hb,fun s X hx => ?_⟩
  let f i := if b < R s i then d.w s i * R s i else 0
  have ub : ∑ i ∈ X, f i ≤ ε := le_trans (sum_le_sum_of_subset_of_nonneg hx (by
    intro i hi _
    have hh := (d.w0 s).1 i hi
    unfold f
    split
    · exact mul_nonneg hh (by linarith)
    · exact le_rfl)) (hR s)
  refine le_trans ?_ (add_le_add_left ub (b*d.mass s X))
  rw [mass,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  have hh := (d.w0 s).1 i (hx hi)
  unfold f
  split
  · exact le_add_of_nonneg_right (by positivity)
  · rw [zero_add,mul_comm b]
    gcongr
    exact le_of_not_gt (by assumption)

end SystemData
end HC
namespace HC.SystemData
open Finset

variable (d : HC.SystemData)
noncomputable def full (s i : ℕ) := d.row s (d.I s) i

lemma row_good {A : ℕ → Finset ℕ} {R : ℕ → ℕ → ℝ} (ha : ∀ s, A s ⊆ d.I s)
    (hr : ∀ s, ∀ i ∈ A s, R s i = d.row s (A s) i) (hu : d.UI R) : d.Good A := by
  intro ε he
  obtain ⟨b,hb,h⟩ := d.UI_piece hu he
  refine ⟨b,hb,fun s X hx => le_trans ?_ (h s X (hx.trans (ha s)))⟩
  apply sum_le_sum
  intro i hi
  rw [hr s i (hx hi)]
  exact mul_le_mul_of_nonneg_left (d.row_mono hx (ha s) (ha s (hx hi)))
    ((d.w0 s).1 i (ha s (hx hi)))

lemma good_union {A B : ℕ → Finset ℕ}
    (ha : ∀ s, A s ⊆ d.I s) (hb : ∀ s, B s ⊆ d.I s) (hd : ∀ s, Disjoint (A s) (B s))
    (hu : d.Good A) (hv : d.Good B) : d.Good (fun s => A s ∪ B s) := by
  intro ε he
  obtain ⟨a,ap,ha'⟩ := hu (ε/4) (by positivity)
  obtain ⟨b,bp,hb'⟩ := hv (ε/4) (by positivity)
  refine ⟨2*a+2*b,by positivity,fun s X hx => ?_⟩
  have hx' : X ⊆ d.I s := hx.trans (union_subset (ha s) (hb s))
  have p : X = (X ∩ A s) ∪ (X ∩ B s) := by rw [← inter_union_distrib_left,inter_eq_left.mpr hx]
  have q := d.divide ((inter_subset_left (s₂ := A s)).trans hx')
    ((inter_subset_left (s₂ := B s)).trans hx')
    ((hd s).mono inter_subset_right inter_subset_right)
  rw [← p] at q
  have m (Y : Finset ℕ) := d.mass_mono (inter_subset_left (s₂ := Y)) hx'
  have h1 := mul_le_mul_of_nonneg_left (m (A s)) ap.le
  have h2 := mul_le_mul_of_nonneg_left (m (B s)) bp.le
  linarith [ha' s (X ∩ A s) inter_subset_right, hb' s (X ∩ B s) inter_subset_right]

lemma good_full (hg : d.Good d.I) : d.UI d.full := by
  obtain ⟨C,hC,h⟩ := hg 1 zero_lt_one
  let M := 1+C
  have hm : 0 < M := by unfold M;positivity
  have bound (s) : d.E s (d.I s) (d.I s) ≤ M := by
    simpa [mass,(d.w0 s).2,M] using h s (d.I s) (Subset.refl _)
  intro ε he
  let u := ε/(2*M)
  have hp : 0 < u := by unfold u; positivity
  obtain ⟨b,hb,hg'⟩ := hg (u*ε/2) (by positivity)
  refine ⟨b/u,by positivity,fun s => ?_⟩
  rw [← sum_filter]
  let X := (d.I s).filter (fun i => b/u < d.full s i)
  have hx : X ⊆ d.I s := filter_subset _ _
  change d.E s X (d.I s) ≤ ε
  have mb : b*d.mass s X ≤ u*d.E s X (d.I s) := by
    rw [mass,E,mul_sum,mul_sum]
    apply sum_le_sum
    intro i hi
    have hi' := (div_lt_iff₀ hp).mp (mem_filter.mp hi).2
    change b < d.row s (d.I s) i*u at hi'
    nlinarith [mul_le_mul_of_nonneg_right hi'.le ((d.w0 s).1 i (hx hi))]
  have mu : u*M = ε/2 := by unfold u;field_simp
  have h2 : u^2*d.E s (d.I s) (d.I s) ≤ u*(ε/2) := by
    rw [← mu,← mul_assoc,← pow_two]
    exact mul_le_mul_of_nonneg_left (bound s) (sq_nonneg u)
  apply le_of_mul_le_mul_left _ hp
  linarith [d.quadratic hx (Subset.refl _) u, hg' s X hx]

variable (H : ℕ → ℕ → ℕ)
def low (N s : ℕ) := (d.I s).filter fun i => H s i < N
def high (N s : ℕ) := (d.I s).filter fun i => N ≤ H s i
def level (h s : ℕ) := (d.I s).filter fun i => H s i = h

noncomputable def diagonal (h s i : ℕ) :=
  if H s i = h then d.row s (d.level H h s) i else 0

lemma diag_UI (hu : d.UI d.full) (h : ℕ) : d.UI (d.diagonal H h) := by
  intro ε he
  obtain ⟨b,hb,hh⟩ := hu ε he
  refine ⟨b,hb,fun s => le_trans ?_ (hh s)⟩
  apply sum_le_sum
  intro i hi
  have hw := (d.w0 s).1 i hi
  have hr : 0 ≤ d.full s i := d.row0 (Subset.refl _) hi
  have hle : d.diagonal H h s i ≤ d.full s i := by
    unfold diagonal
    split
    · exact d.row_mono (filter_subset _ _) (Subset.refl _) hi
    · exact hr
  split
  next h' =>
    rw [ite_eq_left (lt_of_lt_of_le h' hle)]
    exact mul_le_mul_of_nonneg_left hle hw
  next => split <;> positivity

lemma good_low (hu : ∀ h, d.UI (d.diagonal H h)) (N : ℕ) : d.Good (d.low H N) := by
  induction N with
  | zero =>
    intro ε he
    refine ⟨1,zero_lt_one,fun s X hx => ?_⟩
    have hx' : X = ∅ := by simpa [low] using hx
    simpa [hx',E,mass] using he.le
  | succ n ih =>
    have eq : d.low H (n+1) = fun s => d.low H n s ∪ d.level H n s := by
      ext s i
      simp only [low,level,mem_union,mem_filter]
      simp only [Nat.lt_succ_iff,le_iff_lt_or_eq,and_or_left]
    rw [eq]
    refine d.good_union (fun _ => filter_subset _ _) (fun _ => filter_subset _ _) ?_ ih ?_
    · intro s
      refine disjoint_left.mpr fun i hi hj => ?_
      exact (Nat.ne_of_lt (mem_filter.mp hi).2) (mem_filter.mp hj).2
    · exact d.row_good (fun _ => filter_subset _ _) (fun s i hi =>
        ite_eq_left (mem_filter.mp hi).2) (hu n)
end HC.SystemData
namespace HC.SystemData
open Finset
variable (d : HC.SystemData) (H : ℕ → ℕ → ℕ)

lemma high_eq (N s : ℕ) :
    (∑ i ∈ d.I s, ∑ j ∈ d.I s, if N ≤ H s i ∧ N ≤ H s j then
      d.w s i*d.w s j*d.K s i j else 0) = d.E s (d.high H N s) (d.high H N s) := by
  rw [E_eq,high,sum_filter]
  apply sum_congr rfl
  intro i _
  by_cases hi : N ≤ H s i <;> simp [hi,sum_filter]

lemma criterion
    (ht : ∀ ε : ℝ, 0 < ε → ∃ N, ∀ s, d.mass s (d.high H N s) ≤ ε) :
    d.UI d.full ↔ (∀ h, d.UI (d.diagonal H h)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ N, ∀ s, d.E s (d.high H N s) (d.high H N s) ≤ ε) := by
  constructor
  · intro hu
    refine ⟨d.diag_UI H hu, fun ε he => ?_⟩
    have hg : d.Good d.I := d.row_good (fun _ => Subset.refl _) (fun _ _ _ => rfl) hu
    obtain ⟨b,hb,hh⟩ := hg (ε/2) (by positivity)
    obtain ⟨N,hN⟩ := ht (ε/2/b) (by positivity)
    refine ⟨N,fun s => ?_⟩
    linarith [(le_div_iff₀ hb).mp (hN s),hh s (d.high H N s) (filter_subset _ _)]
  · rintro ⟨hu,he⟩
    apply good_full
    intro ε ep
    obtain ⟨N,hN⟩ := he (ε/4) (by positivity)
    obtain ⟨b,hb,hh⟩ := d.good_low H hu N (ε/4) (by positivity)
    refine ⟨2*b,by positivity,fun s X hx => ?_⟩
    let A := X ∩ d.low H N s
    let B := X ∩ d.high H N s
    have ha : A ⊆ X := inter_subset_left
    have hk : B ⊆ X := inter_subset_left
    have p : X = A ∪ B := by
      ext i
      by_cases hi : i ∈ X
      · simp [A,B,hi,low,high,hx hi,lt_or_ge (H s i) N]
      · simp [A,B,hi]
    have hd : Disjoint A B := by
      refine disjoint_left.mpr fun i hi hj => ?_
      exact (not_lt.mpr (mem_filter.mp (mem_inter.mp hj).2).2)
        (mem_filter.mp (mem_inter.mp hi).2).2
    have q := d.divide (ha.trans hx) (hk.trans hx) hd
    rw [← p] at q
    have hb' : d.E s B B ≤ ε/4 :=
      le_trans (d.E_mono inter_subset_right (filter_subset _ _)) (hN s)
    linarith [hh s A inter_subset_right, mul_le_mul_of_nonneg_left (d.mass_mono ha hx) hb.le]
end HC.SystemData

theorem Conjectures.Collatz.EscapeHeightCriterion : (by
  classical
  exact (∀ (I : ℕ → Finset ℕ) (w : ℕ → ℕ → ℝ) (H : ℕ → ℕ → ℕ) (K : ℕ → ℕ → ℕ → ℝ), (∀ s, (∀ i ∈ I s, 0 ≤ w s i) ∧ (∑ i ∈ I s, w s i) = 1) → (∀ s, ∀ i ∈ I s, ∀ j ∈ I s, 0 ≤ K s i j ∧ K s i j = K s j i) → (∀ s, ∀ u : ℕ → ℝ, 0 ≤ ∑ i ∈ I s, ∑ j ∈ I s, u i * K s i j * u j) → (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ s, (∑ i ∈ I s, if N ≤ H s i then w s i else 0) ≤ ε) → let R : ℕ → ℕ → ℝ := fun s i => ∑ j ∈ I s, w s j * K s i j; let A : ℕ → ℕ → ℕ → ℝ := fun h s i => if H s i = h then (∑ j ∈ I s, if H s j = h then w s j * K s i j else 0) else 0; let U : (ℕ → ℕ → ℝ) → Prop := fun X => ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, 0 < B ∧ ∀ s, (∑ i ∈ I s, if B < X s i then w s i * X s i else 0) ≤ ε; (U R ↔ ((∀ h : ℕ, U (A h)) ∧ (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ s, (∑ i ∈ I s, ∑ j ∈ I s, if N ≤ H s i ∧ N ≤ H s j then w s i * w s j * K s i j else 0) ≤ ε))))) := by
  intro I w H K hw hk hp ht R A U
  let d : HC.SystemData := ⟨I,w,K,hw,hk,hp⟩
  have hh : ∀ ε : ℝ, 0 < ε → ∃ N, ∀ s, d.mass s (d.high H N s) ≤ ε := by
    simpa only [HC.SystemData.mass,HC.SystemData.high,Finset.sum_filter,d] using ht
  have ha : A = d.diagonal H := by
    funext h s i
    simp only [A,HC.SystemData.diagonal,HC.SystemData.row,HC.SystemData.level,Finset.sum_filter,d]
  rw [ha]
  have hc := d.criterion H hh
  simp_rw [← d.high_eq H] at hc
  exact hc
