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
    weight f = Finset.card {x | f x ≠ 0} := by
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

variable {X Y I K : Type} [Field K]

def projectedRepeats (s : Finset X) (f : X → Y) :=
  s.filter (fun x => ∃ y ∈ s, y ≠ x ∧ f y = f x)

theorem projection_collisions (s : Finset X) (maps : I → X → Y)
    (jobs : Finset I) (hn : jobs.Nonempty) (q : ℕ)
    (hc : ∀ x ∈ s, ∀ y ∈ s, y ≠ x → q * Finset.card {i ∈ jobs | maps i y = maps i x} ≤ jobs.card) :
    ∃ i ∈ jobs, q * Finset.card (projectedRepeats s (maps i)) ≤ Finset.card s * (Finset.card s-1) := by
  apply exists_le_of_sum_le hn
  let b := fun (i : I) (x y : X) => if maps i y = maps i x then 1 else (0 : ℕ)
  have h1 (i : I) (x : X) :
      (if ∃ y ∈ s, y ≠ x ∧ maps i y = maps i x then 1 else 0) ≤
        ∑ y ∈ s.erase x, b i x y := by
    split
    · rename_i hx
      obtain ⟨y,hy,hn',he⟩ := hx
      have hle := single_le_sum (f := b i x) (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨hn',hy⟩)
      simpa [b,he] using hle
    · exact Nat.zero_le _
  calc
    _ ≤ ∑ i ∈ jobs, q * (∑ x ∈ s, ∑ y ∈ s.erase x, b i x y) := by
      refine sum_le_sum fun i _ => Nat.mul_le_mul_left q ?_
      rw [projectedRepeats, card_filter]
      exact sum_le_sum (fun x _ => h1 i x)
    _ = ∑ x ∈ s, ∑ y ∈ s.erase x, q * (∑ i ∈ jobs, b i x y) := by
      simp only [mul_sum]
      rw [sum_comm]
      exact sum_congr rfl (fun _ _ => sum_comm)
    _ ≤ ∑ x ∈ s, ∑ _y ∈ s.erase x, jobs.card := by
      refine sum_le_sum fun x hx => sum_le_sum fun y hy => ?_
      have ht := hc x hx y (mem_erase.mp hy).2 (mem_erase.mp hy).1
      rw [card_filter] at ht
      exact ht
    _ = _ := by
      simp only [sum_const, smul_eq_mul]
      calc
        _ = ∑ _x ∈ s, (Finset.card s-1) * jobs.card := by
          exact sum_congr rfl fun _ hx => by rw [card_erase_of_mem hx]
        _ = _ := by simp [mul_comm, mul_left_comm]

def testProduct (L : List (X → K)) (x : X) := (L.map (fun g => g x)).prod

theorem product_active (L : List (X → K)) (x : X) :
    testProduct L x ≠ 0 ↔ ∀ g ∈ L, g x ≠ 0 := by
  induction L with
  | nil => simp [testProduct]
  | cons f L ih =>
    rw [show testProduct (f::L) x = f x * testProduct L x by simp [testProduct]]
    simp [ih]

def WeightedZero (A : Set (X → K)) (s : Finset X) (w : X → K) (d : ℕ) : Prop :=
  (∀ x ∈ s, w x ≠ 0) ∧
    ∀ L : List (X → K), (∀ f ∈ L, f ∈ A) → L.length ≤ d →
      ∑ x ∈ s, w x * testProduct L x = 0

def residual (s : Finset X) (L : List (X → K)) :=
  s.filter (fun x => ∀ g ∈ L, g x ≠ 0)

theorem residual_weight {A : Set (X → K)} {s : Finset X} {w : X → K} {d e : ℕ}
    (h : WeightedZero A s w d) (L : List (X → K)) (hl : ∀ f ∈ L, f ∈ A)
    (ht : L.length + e ≤ d) :
    WeightedZero A (residual s L) (fun x => w x * testProduct L x) e := by
  constructor
  · intro x hx
    obtain ⟨hx,hy⟩ := mem_filter.mp hx
    exact mul_ne_zero (h.1 x hx) ((product_active L x).mpr hy)
  · intro M hm hb
    have hu : ∀ f ∈ L ++ M, f ∈ A := by
      intro f hf
      exact (List.mem_append.mp hf).elim (hl f) (hm f)
    rw [residual, sum_filter]
    refine (sum_congr rfl ?_).trans (h.2 (L ++ M) hu (by rw [List.length_append]; omega))
    intro x _
    rw [show testProduct (L ++ M) x = testProduct L x * testProduct M x by simp [testProduct]]
    by_cases hx : testProduct L x = 0
    · simp [← product_active, hx]
    · split
      · rw [mul_assoc]
      · rename_i hne
        exact (hne ((product_active L x).mp hx)).elim

def fiberWeight (s : Finset X) (w : X → K) (f : X → Y) (y : Y) :=
  ∑ x ∈ s with f x = y, w x

def pushed (s : Finset X) (w : X → K) (f : X → Y) :=
  (s.image f).filter (fun y => fiberWeight s w f y ≠ 0)

theorem cancelled_pair {A : Set (X → K)} {s : Finset X} {w : X → K} {d : ℕ}
    (h : WeightedZero A s w d) (f : X → Y) {x : X} (hx : x ∈ s)
    (hc : f x ∉ pushed s w f) : x ∈ projectedRepeats s f := by
  refine mem_filter.mpr ⟨hx, ?_⟩
  by_contra hn
  apply hc
  refine mem_filter.mpr ⟨mem_image_of_mem _ hx, ?_⟩
  have ht : s.filter (fun y => f y = f x) = {x} := by
    ext y
    rw [mem_filter, mem_singleton]
    constructor
    · exact fun hy => by_contra fun hne => hn ⟨y,hy.1,hne,hy.2⟩
    · rintro rfl
      exact ⟨hx,rfl⟩
  rw [fiberWeight, ht, sum_singleton]
  exact h.1 x hx

theorem projection_weight {A : Set (X → K)} {B : Set (Y → K)} {s : Finset X}
    {w : X → K} {d : ℕ} (h : WeightedZero A s w d) (f : X → Y)
    (hf : ∀ g ∈ B, g ∘ f ∈ A) :
    WeightedZero B (pushed s w f) (fiberWeight s w f) d := by
  refine ⟨fun _ hy => (mem_filter.mp hy).2, ?_⟩
  intro L hl ht
  let M := L.map (fun g => g ∘ f)
  have hm : ∀ g ∈ M, g ∈ A := by
    intro g hg
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hg
    exact hf _ (hl _ ha)
  have he := h.2 M hm (by simpa [M] using ht)
  rw [pushed, sum_filter]
  rw [← sum_fiberwise_of_maps_to (s := s) (t := s.image f) (g := f)
    (fun x hx => mem_image_of_mem _ hx)] at he
  refine (sum_congr rfl ?_).trans he
  intro y _
  rw [show (if fiberWeight s w f y ≠ 0 then fiberWeight s w f y * testProduct L y else 0)
      = fiberWeight s w f y * testProduct L y by
    by_cases h0 : fiberWeight s w f y = 0 <;> simp [h0]]
  rw [fiberWeight, sum_mul]
  refine sum_congr rfl fun x hx => ?_
  simp [M, testProduct, Function.comp_def, (mem_filter.mp hx).2]

end CyclicSupport
end
end

section
namespace CyclicSupport

def lineBudget (r : ℕ) := r - r / 3

def planeLimit (h r : ℕ) := lineBudget r * (h + r / 3)

def testDegree (h r : ℕ) := h + r - 3

theorem line_budget_lt {k r : ℕ} : k < lineBudget r ↔ 3*k < 2*r := by
  unfold lineBudget
  omega

private theorem plane_limit_mono {h i j : ℕ} (hij : i ≤ j) :
    planeLimit h i ≤ planeLimit h j := by
  unfold planeLimit lineBudget
  exact Nat.mul_le_mul (by omega) (by omega)

private theorem plane_limit_lower (h r : ℕ) : 2*r*h ≤ 3 * planeLimit h r := by
  have hb : 2*r ≤ 3 * lineBudget r := by unfold lineBudget; omega
  unfold planeLimit
  nlinarith only [Nat.mul_le_mul hb (show h ≤ h + r / 3 by omega)]

private theorem plane_limit_ratio {h r : ℕ} (hh : 8 ≤ h) (hr : r ≤ h+3) :
    3 * planeLimit h r < 4 * (r/3 + 1) * (2*h+1) := by
  unfold planeLimit lineBudget
  by_cases hb : r = 3*(r/3)+2
  · have ht : 3*(h+r/3) < 2*(2*h+1) := by omega
    have h0 : r-r/3 = 2*(r/3+1) := by omega
    rw [h0]
    nlinarith only [Nat.mul_lt_mul_of_pos_left ht (show 0 < 2*(r/3+1) by omega)]
  · have ht : 3*(h+r/3) ≤ 4*h+3 := by omega
    have h0 : r-r/3 ≤ 2*(r/3)+1 := by omega
    nlinarith only [Nat.mul_le_mul h0 ht, show 2*(r/3) < 4*h+1 by omega]

private theorem small_plane_ratio :
    ∀ h : Fin 24, ∀ r : Fin 27, 8 ≤ h.val → 1 ≤ r.val → r.val ≤ h.val+3 →
    (planeLimit h.val r.val)^2 < (2*h.val+1)^2 * planeLimit h.val (r.val/3+1) := by
  decide +kernel

theorem projection_residual_bound {h r k : ℕ} (hh : 8 ≤ h) (hr : r ≤ h+3)
    (hk : k < lineBudget r) :
    (planeLimit h r)^2 < (2*h+1)^2 * planeLimit h (r-k) := by
  have hk' := line_budget_lt.mp hk
  have h1 : r/3+1 ≤ r-k := by omega
  refine lt_of_lt_of_le ?_ (Nat.mul_le_mul_left _ (plane_limit_mono h1))
  by_cases hs : h < 24
  · exact small_plane_ratio ⟨h,hs⟩ ⟨r,by omega⟩ hh (by simp; omega) hr
  have u := plane_limit_ratio hh hr
  have v : 16*(r/3+1)^2 ≤ 9 * planeLimit h (r/3+1) := by
    have t : 8*(r/3+1) ≤ 3*(h + (r/3+1)/3) := by omega
    have l : 2*(r/3+1) ≤ 3*lineBudget (r/3+1) := by unfold lineBudget; omega
    unfold planeLimit
    nlinarith only [Nat.mul_le_mul l t]
  have hu : (3*planeLimit h r)^2 < (4*(r/3+1)*(2*h+1))^2 := Nat.pow_lt_pow_left u (by decide)
  nlinarith only [hu, Nat.mul_le_mul_left ((2*h+1)^2) v]

theorem plane_limit_small {h r : ℕ} (hh : 8 ≤ h) (hr : r ≤ h+3) (hp : 0 < r) :
    planeLimit h r < (2*h+1)^2 := by
  have hs := projection_residual_bound hh hr (k := 0) (line_budget_lt.mpr (by omega))
  rw [Nat.sub_zero, sq (planeLimit h r)] at hs
  exact lt_of_mul_lt_mul_right' hs

theorem projection_piece_bound {h r k : ℕ} (hh : 8 ≤ h) (hr : r ≤ h+3)
    (hk : k < lineBudget r) (ht : 2 ≤ k) :
    planeLimit h r ≤ k * planeLimit h (r-(k-1)) := by
  have hk' := line_budget_lt.mp hk
  have hb : 3*planeLimit h r ≤ 4*(r-1)*h := by
    have hz : (r+1)*r ≤ 3*(r-3)*h := by
      have h4 : 4 ≤ r := by omega
      by_cases h8 : r < 8
      · interval_cases r <;> simp <;> omega
      · have hu : r-3 ≤ h := by omega
        nlinarith [Nat.mul_le_mul_left (r-3) hu, show r-3+3 = r by omega]
    have ha : 3*lineBudget r ≤ 2*(r+1) := by unfold lineBudget; omega
    have hc : 3*(h+r/3) ≤ 3*h+r := by omega
    unfold planeLimit
    nlinarith [Nat.mul_le_mul ha hc, show r-3+3 = r by omega, show r-1+1 = r by omega]
  have hi : 2*(r-1) ≤ k*(r-(k-1)) := by
    zify
    simp only [Nat.cast_sub (show 1 ≤ r by omega), Nat.cast_sub (show k-1 ≤ r by omega),
      Nat.cast_sub (show 1 ≤ k by omega), Nat.cast_one]
    nlinarith [show (2 : ℤ) ≤ k by omega, show (k : ℤ)+1 ≤ r by omega]
  nlinarith only [hb, Nat.mul_le_mul_right h hi,
    Nat.mul_le_mul_left k (plane_limit_lower h (r-(k-1)))]

theorem short_support_degree {m h r : ℕ} (hh : 8 ≤ h) (hp : 0 < r)
    (hm : m < planeLimit h r) (hs : m ≤ h) : m ≤ testDegree h r + 1 := by
  unfold testDegree
  by_cases he : r = 1
  · subst r
    simp [planeLimit, lineBudget] at hm
    omega
  · omega

end CyclicSupport
end

section
open Finset
open scoped Classical
noncomputable section
namespace CyclicSupport

variable {X Y K : Type} [Field K]

def Separates (A : Set (X → K)) : Prop :=
  ∀ x y : X, y ≠ x → ∃ g ∈ A, g x ≠ 0 ∧ g y = 0

theorem weighted_short {A : Set (X → K)} {s : Finset X} {w : X → K} {d : ℕ}
    (ha : Separates A) (hn : s.Nonempty) (hm : Finset.card s ≤ d+1) (hz : WeightedZero A s w d) :
    False := by
  obtain ⟨x,hx⟩ := hn
  have ht : ∀ y, ∃ g : X → K, y ≠ x → g ∈ A ∧ g x ≠ 0 ∧ g y = 0 := by
    intro y
    by_cases h : y = x
    · exact ⟨0, fun h' => (h' h).elim⟩
    obtain ⟨g,hg⟩ := ha x y h
    exact ⟨g,fun _ => hg⟩
  choose g hg using ht
  let L := (s.erase x).toList.map g
  have hL : ∀ f ∈ L, f ∈ A := by
    intro f hf
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hf
    exact (hg y (mem_erase.mp (mem_toList.mp hy)).1).1
  have hl : L.length ≤ d := by
    unfold L
    rw [List.length_map, length_toList, card_erase_of_mem hx]
    omega
  have h := hz.2 L hL hl
  have h0 (y : X) (hy : y ∈ s) (hne : y ≠ x) : w y * testProduct L y = 0 := by
    have ht' : g y ∈ L :=
      List.mem_map.mpr ⟨y,mem_toList.mpr (mem_erase.mpr ⟨hne,hy⟩),rfl⟩
    have hu : testProduct L y = 0 := by
      by_contra h'
      exact ((product_active L y).mp h' _ ht') (hg y hne).2.2
    rw [hu, mul_zero]
  rw [sum_eq_single_of_mem x hx h0] at h
  apply (mul_ne_zero (hz.1 x hx) ?_) h
  apply (product_active L x).mpr
  intro f hf
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hf
  exact (hg y (mem_erase.mp (mem_toList.mp hy)).1).2.1

def PlaneReduction (B : Set (Y → K)) (h r : ℕ) : Prop :=
  ∀ (t : Finset Y) (v : Y → K), t.Nonempty → Finset.card t < planeLimit h r →
    WeightedZero B t v (testDegree h r) →
    ∃ L : Finset (Y → K), Finset.card L < lineBudget r ∧
      (∀ g ∈ L, g ∈ B) ∧ (∀ y ∈ t, ∃ g ∈ L, g y = 0) ∧
      ∀ g ∈ L, ∃ y ∈ t, ∀ a ∈ L.erase g, a y ≠ 0

def PlaneMaps (A : Set (X → K)) (B : Set (Y → K)) (h : ℕ) : Prop :=
  ∀ s : Finset X, h < Finset.card s → ∃ f : X → Y, (∀ g ∈ B, g ∘ f ∈ A) ∧
    (∀ g ∈ B, ∃ x ∈ s, g (f x) ≠ 0) ∧
    (2*h+1)^2 * Finset.card (projectedRepeats s f) ≤ Finset.card s*(Finset.card s-1)

def pullList (f : X → Y) (L : Finset (Y → K)) := L.toList.map (fun g => g ∘ f)

theorem residual_pull {s : Finset X} {f : X → Y} {L : Finset (Y → K)} {x : X} :
    x ∈ residual s (pullList f L) ↔ x ∈ s ∧ ∀ g ∈ L, g (f x) ≠ 0 := by
  simp [residual, pullList]

omit [Field K] in
private theorem pull_works {A : Set (X → K)} {B : Set (Y → K)} {f : X → Y}
    {L : Finset (Y → K)} (hf : ∀ g ∈ B, g ∘ f ∈ A) (hl : ∀ g ∈ L, g ∈ B) :
    ∀ a ∈ pullList f L, a ∈ A := by
  intro a ha
  obtain ⟨g,hg,rfl⟩ := List.mem_map.mp ha
  exact hf _ (hl _ (mem_toList.mp hg))

theorem smallest_exclusive {s : Finset X} {f : X → Y} {L : Finset (Y → K)}
    (hn : L.Nonempty) (hc : ∀ x ∈ s, ∃ g ∈ L, g (f x) = 0)
    (he : ∀ g ∈ L, ∃ x ∈ s, ∀ a ∈ L.erase g, a (f x) ≠ 0) :
    ∃ g ∈ L, (residual s (pullList f (L.erase g))).Nonempty ∧
      Finset.card L * Finset.card (residual s (pullList f (L.erase g))) ≤ Finset.card s := by
  let part := fun g => residual s (pullList f (L.erase g))
  have hd : (↑L : Set (Y → K)).PairwiseDisjoint part := by
    apply pairwiseDisjoint_iff.mpr
    intro a _ b _ hab
    obtain ⟨x,hx⟩ := hab
    obtain ⟨ha,hb⟩ := mem_inter.mp hx
    obtain ⟨hs,ha'⟩ := residual_pull.mp ha
    obtain ⟨c,hc',hz⟩ := hc x hs
    have hca : c = a := by
      by_contra h
      exact ha' c (mem_erase.mpr ⟨h,hc'⟩) hz
    have hcb : c = b := by
      by_contra h
      exact (residual_pull.mp hb).2 c (mem_erase.mpr ⟨h,hc'⟩) hz
    exact hca.symm.trans hcb
  have hu : L.biUnion part ⊆ s := by
    intro x hx
    obtain ⟨a,_,ha⟩ := mem_biUnion.mp hx
    exact (residual_pull.mp ha).1
  obtain ⟨g,hg,hmin⟩ := L.exists_min_image (fun a => Finset.card (part a)) hn
  obtain ⟨x,hx,ha⟩ := he g hg
  refine ⟨g,hg,⟨x,residual_pull.mpr ⟨hx,ha⟩⟩,?_⟩
  calc
    Finset.card L * Finset.card (part g) = ∑ _a ∈ L, Finset.card (part g) := by simp
    _ ≤ ∑ a ∈ L, Finset.card (part a) := sum_le_sum hmin
    _ = Finset.card (L.biUnion part) := (card_biUnion hd).symm
    _ ≤ Finset.card s := card_le_card hu

theorem plane_lift {A : Set (X → K)} {B : Set (Y → K)} {h : ℕ}
    (hh : 8 ≤ h) (ha : Separates A) (hm : PlaneMaps A B h)
    (hp : ∀ r, 0 < r → r ≤ h+3 → PlaneReduction B h r)
    (r : ℕ) (hr : 0 < r) (hr' : r ≤ h+3) {s : Finset X} {w : X → K}
    (hn : s.Nonempty) (hs : Finset.card s < planeLimit h r) (hz : WeightedZero A s w (testDegree h r)) :
    False := by
  induction r using Nat.strong_induction_on generalizing s w with
  | ind r ih =>
    by_cases hshort : Finset.card s ≤ h
    · exact weighted_short ha hn (short_support_degree hh hr hs hshort) hz
    obtain ⟨f,hf,hwide,hc⟩ := hm s (by omega)
    have hs' : Finset.card s < (2*h+1)^2 := lt_trans hs (plane_limit_small hh hr' hr)
    have hcl : Finset.card (projectedRepeats s f) < Finset.card s := by
      apply Nat.lt_of_mul_lt_mul_left (a := (2*h+1)^2)
      refine lt_of_le_of_lt hc ?_
      rw [mul_comm ((2*h+1)^2)]
      exact Nat.mul_lt_mul_of_pos_left (by omega) (card_pos.mpr hn)
    have hu : (pushed s w f).Nonempty := by
      by_contra he
      have he' : s ⊆ projectedRepeats s f := by
        intro x hx
        exact cancelled_pair hz f hx (fun hx' => he ⟨_,hx'⟩)
      exact (not_le.mpr hcl) (card_le_card he')
    have ht : Finset.card (pushed s w f) < planeLimit h r :=
      lt_of_le_of_lt ((card_filter_le _ _).trans card_image_le) hs
    obtain ⟨L,hk,hL,hcov,hex⟩ := hp r hr hr' _ _ hu ht (projection_weight hz f hf)
    obtain ⟨y,hy⟩ := hu
    obtain ⟨g,hg,_⟩ := hcov y hy
    have hne : L.Nonempty := ⟨g,hg⟩
    have hk1 : 0 < Finset.card L := card_pos.mpr hne
    have hk2 := line_budget_lt.mp hk
    have hw : ∀ g ∈ L, ∃ x ∈ s, ∀ a ∈ L.erase g, a (f x) ≠ 0 := by
      intro a h
      obtain ⟨u,hv,hz'⟩ := hex _ h
      obtain ⟨x,hx,rfl⟩ := mem_image.mp (mem_filter.mp hv).1
      exact ⟨x,hx,hz'⟩
    by_cases hnew : (residual s (pullList f L)).Nonempty
    · have ht' : residual s (pullList f L) ⊆ projectedRepeats s f := by
        intro x hx
        obtain ⟨hx',hit⟩ := residual_pull.mp hx
        apply cancelled_pair hz f hx'
        intro h
        obtain ⟨a,ha',he⟩ := hcov _ h
        exact hit _ ha' he
      have hc' : Finset.card (residual s (pullList f L)) < planeLimit h (r-Finset.card L) := by
        refine lt_of_le_of_lt (card_le_card ht') ?_
        apply Nat.lt_of_mul_lt_mul_left (a := (2*h+1)^2)
        refine lt_of_le_of_lt hc (lt_trans ?_ (projection_residual_bound hh hr' hk))
        rw [sq]
        exact Nat.mul_lt_mul_of_lt_of_le hs (by omega) (by omega)
      exact ih (r-Finset.card L) (by omega) (by omega) (by omega) hnew hc'
        (residual_weight hz _ (pull_works hf hL) (by simp [pullList,testDegree]; omega))
    · have hc' : ∀ x ∈ s, ∃ a ∈ L, a (f x) = 0 := by
        intro x hx
        by_contra he
        exact hnew ⟨x,residual_pull.mpr ⟨hx,fun a ha' ht' => he ⟨a,ha',ht'⟩⟩⟩
      have htwo : 2 ≤ Finset.card L := by
        by_contra he
        obtain ⟨a,ha'⟩ := card_eq_one.mp (show Finset.card L = 1 by omega)
        obtain ⟨x,hx,hv⟩ := hwide a (hL a (by simp [ha']))
        obtain ⟨b,hb,ht'⟩ := hc' x hx
        have hba : b = a := by simpa [ha'] using hb
        exact hv (hba ▸ ht')
      obtain ⟨a,ha',hv,hsize⟩ := smallest_exclusive hne hc' hw
      have hstep := projection_piece_bound hh hr' hk htwo
      have hb := Nat.lt_of_mul_lt_mul_left
        (lt_of_le_of_lt hsize (lt_of_lt_of_le hs hstep))
      have hsub : ∀ b ∈ L.erase a, b ∈ B := fun b h => hL b (mem_erase.mp h).2
      exact ih (r-(Finset.card L-1)) (by omega) (by omega) (by omega) hv hb
        (residual_weight hz _ (pull_works hf hsub)
          (by simp [pullList,testDegree,card_erase_of_mem ha']; omega))

end CyclicSupport
end
end

section
open Finset
open scoped Classical
noncomputable section
namespace CyclicSupport

variable {X K : Type} [Field K]

def affinePlaneTests (K : Type) [Field K] : Set (K × K → K) :=
  {g | ∃ c a b : K, g = (fun z => c + a*z.1 + b*z.2) ∧ (c ≠ 0 ∨ a ≠ 0 ∨ b ≠ 0)}

def LineCap (A : Submodule K (X → K)) (h : ℕ) : Prop :=
  ∀ (s : Finset X) (u : X → K),
    (∀ g ∈ A, ∃ m c : K, ∀ x ∈ s, g x = m * u x + c) → Finset.card s ≤ h

def Anchor (a b : X → K) (x y z : X) : Prop :=
  a x = 0 ∧ a y = 1 ∧ a z = 0 ∧ b x = 0 ∧ b y = 0 ∧ b z = 1

theorem anchor_triple {A : Submodule K (X → K)} {h : ℕ} (ha : Separates (A : Set (X → K)))
    (ho : (1 : X → K) ∈ A) (hl : LineCap A h) (hh : 1 ≤ h)
    (s : Finset X) (hs : h < Finset.card s) :
    ∃ x ∈ s, ∃ y ∈ s, ∃ z ∈ s, ∃ a ∈ A, ∃ b ∈ A, Anchor a b x y z := by
  obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp (show 1 < Finset.card s by omega)
  obtain ⟨f,hf,hn,h0⟩ := ha y x hxy
  let u := (f y)⁻¹ • f
  have hu : u ∈ A := A.smul_mem _ hf
  have hux : u x = 0 := by simp [u,h0]
  have huy : u y = 1 := by simp [u,hn]
  have hb : ∃ g ∈ A, ∃ z ∈ s, g z ≠ (g y-g x) * u z + g x := by
    by_contra! hn'
    exact (not_le.mpr hs) (hl s u fun g hg => ⟨g y-g x,g x,hn' g hg⟩)
  obtain ⟨g,hg,z,hz,he⟩ := hb
  let v := g - ((g y-g x) • u + g x • (1 : X → K))
  have hv : v ∈ A := A.sub_mem hg (A.add_mem (A.smul_mem _ hu) (A.smul_mem _ ho))
  have hvx : v x = 0 := by simp [v,hux]
  have hvy : v y = 0 := by simp [v,huy]
  have hvz : v z ≠ 0 := by simpa [v, sub_ne_zero] using he
  let b := (v z)⁻¹ • v
  have hb' : b ∈ A := A.smul_mem _ hv
  refine ⟨x,hx,y,hy,z,hz,u - u z • b,A.sub_mem hu (A.smul_mem _ hb'),b,hb',?_⟩
  simp [Anchor,b,hux,huy,hvx,hvy,hvz]

variable [Fintype X] [Fintype K]

def offsets (A : Submodule K (X → K)) (x y z : X) :=
  univ.filter (fun u : X → K => u ∈ A ∧ u x = 0 ∧ u y = 0 ∧ u z = 0)

theorem offset_zero (A : Submodule K (X → K)) (x y z : X) :
    (0 : X → K) ∈ offsets A x y z := by simp [offsets]

theorem offset_pair {A : Submodule K (X → K)} {x y z i j : X} {v : X → K}
    (hv : v ∈ offsets A x y z) (hd : v i ≠ v j) (a : X → K) :
    Fintype.card K * Finset.card {u ∈ offsets A x y z | (a+u) i = (a+u) j} ≤ Finset.card (offsets A x y z) := by
  let H := offsets A x y z
  let T := H.filter (fun u => (a+u) i = (a+u) j)
  let D : Finset (K × (X → K)) := univ ×ˢ T
  let F := fun b : K × (X → K) => b.2 + b.1 • v
  have h1 : Set.MapsTo F (↑D) (↑H) := by
    rintro ⟨t,u⟩ ht
    obtain ⟨hu,_⟩ := mem_filter.mp (mem_product.mp ht).2
    change u ∈ H at hu
    obtain ⟨hu0,hux,huy,huz⟩ := (mem_filter.mp hu).2
    obtain ⟨hv0,hvx,hvy,hvz⟩ := (mem_filter.mp hv).2
    refine mem_filter.mpr ⟨mem_univ _, A.add_mem hu0 (A.smul_mem _ hv0), ?_⟩
    simp [F,hux,huy,huz,hvx,hvy,hvz]
  have h2 : Set.InjOn F (↑D) := by
    rintro ⟨t,u⟩ ht ⟨q,w⟩ hq he
    have hu : a i + u i = a j + u j := (mem_filter.mp (mem_product.mp ht).2).2
    have hw : a i + w i = a j + w j := (mem_filter.mp (mem_product.mp hq).2).2
    have hi : u i + t*v i = w i + q*v i := congrFun he i
    have hj : u j + t*v j = w j + q*v j := congrFun he j
    have htq : t = q := by
      apply mul_right_cancel₀ (sub_ne_zero.mpr hd)
      linear_combination hi - hj - hu + hw
    subst q
    exact Prod.ext rfl (add_right_cancel (show u + t • v = w + t • v from he))
  simpa only [D,card_product,card_univ] using card_le_card_of_injOn F h1 h2

def anchoredMap (a b : X → K) (u : (X → K) × (X → K)) (i : X) :=
  ((a+u.1) i,(b+u.2) i)

theorem anchor_offset {A : Submodule K (X → K)} {x y z : X} {a b : X → K}
    (h : Anchor a b x y z) {u : (X → K) × (X → K)}
    (hu : u ∈ offsets A x y z ×ˢ offsets A x y z) :
    Anchor (a+u.1) (b+u.2) x y z := by
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := h
  obtain ⟨_,hx,hy,hz⟩ := (mem_filter.mp (mem_product.mp hu).1).2
  obtain ⟨_,hx',hy',hz'⟩ := (mem_filter.mp (mem_product.mp hu).2).2
  simp [Anchor,h1,h2,h3,h4,h5,h6,hx,hy,hz,hx',hy',hz']

theorem anchor_collision {A : Submodule K (X → K)} {x y z i j : X} {a b : X → K}
    (ha : Separates (A : Set (X → K))) (ho : (1 : X → K) ∈ A)
    (hab : Anchor a b x y z) (ha' : a ∈ A) (hb' : b ∈ A) (hne : i ≠ j) :
    (Fintype.card K)^2 *
      Finset.card {u ∈ offsets A x y z ×ˢ offsets A x y z | anchoredMap a b u i = anchoredMap a b u j} ≤
        Finset.card (offsets A x y z ×ˢ offsets A x y z) := by
  let H := offsets A x y z
  let jobs := H ×ˢ H
  let S := jobs.filter fun u => anchoredMap a b u i = anchoredMap a b u j
  by_cases hs : S.Nonempty
  · obtain ⟨u,hu⟩ := hs
    obtain ⟨hj,he⟩ := mem_filter.mp hu
    have hu1 := (mem_filter.mp (mem_product.mp hj).1).2.1
    have hu2 := (mem_filter.mp (mem_product.mp hj).2).2.1
    obtain ⟨hx,hy,hz,hx',hy',hz'⟩ := anchor_offset hab hj
    obtain ⟨g,hg,gn,g0⟩ := ha j i hne
    let v := g - (g x • (1 : X → K) + (g y - g x) • (a + u.1) + (g z - g x) • (b + u.2))
    have hv : v ∈ H := by
      refine mem_filter.mpr ⟨mem_univ _, A.sub_mem hg (A.add_mem (A.add_mem (A.smul_mem _ ho)
        (A.smul_mem _ (A.add_mem ha' hu1))) (A.smul_mem _ (A.add_mem hb' hu2))),?_⟩
      simp only [v,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.one_apply]
      simp only [Pi.add_apply] at hx hy hz hx' hy' hz'
      simp [hx,hy,hz,hx',hy',hz']
    have hd : v i ≠ v j := by
      have h1 : a i + u.1 i = a j + u.1 j := congrArg Prod.fst he
      have h2 : b i + u.2 i = b j + u.2 j := congrArg Prod.snd he
      simp only [v, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, h1,h2]
      intro h'
      exact gn ((sub_left_inj.mp h').symm.trans g0)
    have ht : S = H.filter (fun w => (a+w) i = (a+w) j) ×ˢ
        H.filter (fun w => (b+w) i = (b+w) j) := by
      ext w
      simp only [S,jobs,mem_filter,mem_product,anchoredMap,Prod.mk.injEq]
      tauto
    change (Fintype.card K)^2 * Finset.card S ≤ jobs.card
    rw [ht,card_product,show jobs.card = Finset.card H * Finset.card H by rw [← card_product],sq]
    exact le_trans (le_of_eq (mul_mul_mul_comm _ _ _ _))
      (Nat.mul_le_mul (offset_pair hv hd a) (offset_pair hv hd b))
  · change (Fintype.card K)^2 * Finset.card S ≤ jobs.card
    simp [not_nonempty_iff_eq_empty.mp hs]

theorem affine_maps {A : Submodule K (X → K)} {h : ℕ}
    (ha : Separates (A : Set (X → K))) (ho : (1 : X → K) ∈ A)
    (hl : LineCap A h) (hh : 1 ≤ h) (hc : Fintype.card K = 2*h+1) :
    PlaneMaps (A : Set (X → K)) (affinePlaneTests K) h := by
  intro s hs
  obtain ⟨x,hx,y,hy,z,hz,a,ha',b,hb',hab⟩ := anchor_triple ha ho hl hh s hs
  let H := offsets A x y z
  have hn : (H ×ˢ H).Nonempty := ⟨(0,0),mem_product.mpr ⟨offset_zero _ _ _ _,offset_zero _ _ _ _⟩⟩
  obtain ⟨u,hu,hc'⟩ := projection_collisions s (anchoredMap a b) _ hn (Fintype.card K ^ 2)
    (fun _ _ _ _ hne => by
      convert anchor_collision ha ho hab ha' hb' hne using 1
      congr 3)
  rw [hc] at hc'
  refine ⟨anchoredMap a b u,?_,?_,hc'⟩
  · rintro _ ⟨c,r,t,rfl,_⟩
    have h1 := (mem_filter.mp (mem_product.mp hu).1).2.1
    have h2 := (mem_filter.mp (mem_product.mp hu).2).2.1
    have h' := A.add_mem (A.add_mem (A.smul_mem c ho) (A.smul_mem r (A.add_mem ha' h1)))
      (A.smul_mem t (A.add_mem hb' h2))
    have he : (fun z : K × K => c + r*z.1 + t*z.2) ∘ anchoredMap a b u =
        c • (1 : X → K) + r • (a + u.1) + t • (b + u.2) := by
      ext i
      simp [anchoredMap,mul_add]
    rw [he]
    exact h'
  · rintro _ ⟨c,r,t,rfl,h⟩
    by_contra! he
    obtain ⟨h1,h2,h3,h4,h5,h6⟩ := anchor_offset hab hu
    have atX := he _ hx
    have atY := he _ hy
    have atZ := he _ hz
    simp only [anchoredMap,h1,h2,h3,h4,h5,h6,mul_zero,mul_one,add_zero] at atX atY atZ
    simp [atX] at atY atZ
    simp [atX,atY,atZ] at h

theorem thin_interpolation {A : Submodule K (X → K)} {h : ℕ}
    (ha : Separates (A : Set (X → K))) (ho : (1 : X → K) ∈ A) (hl : LineCap A h)
    (hh : 8 ≤ h) (hc : Fintype.card K = 2*h+1)
    (hp : ∀ r, 0 < r → r ≤ h+3 → PlaneReduction (affinePlaneTests K) h r)
    (r : ℕ) (hr : 0 < r) (hr' : r ≤ h+3) {s : Finset X} {w : X → K}
    (hn : s.Nonempty) (hs : Finset.card s < planeLimit h r)
    (hz : WeightedZero (A : Set (X → K)) s w (testDegree h r)) :
    False :=
  plane_lift hh ha (affine_maps ha ho hl (by omega) hc) hp r hr hr' hn hs hz

end CyclicSupport
end
end

set_option maxHeartbeats 4000000 in
theorem Conjectures.ArxivProblems.NoncollinearProjectionCollisionBound :
  (by
  classical
  exact ∀ (X K : Type) [Field K] [Fintype X] [Fintype K] (A : Submodule K (X → K)) (h : ℕ),
    (∀ x y : X, y ≠ x → ∃ g ∈ A, g x ≠ 0 ∧ g y = 0) →
    (1 : X → K) ∈ A →
    (∀ (T : Finset X) (u : X → K), (∀ g ∈ A, ∃ m c : K, ∀ x ∈ T, g x = m*u x+c) →
      T.card ≤ h) → 1 ≤ h → Fintype.card K = 2*h+1 →
    let B : Set (K × K → K) := {g | ∃ c a b : K, g = (fun z => c + a*z.1 + b*z.2) ∧
      (c ≠ 0 ∨ a ≠ 0 ∨ b ≠ 0)}
    ∀ S : Finset X, h < S.card → ∃ f : X → K × K,
      (∀ g ∈ B, g ∘ f ∈ A) ∧ (∀ g ∈ B, ∃ x ∈ S, g (f x) ≠ 0) ∧
      (2*h+1)^2 * (S.filter fun x => ∃ y ∈ S, y ≠ x ∧ f y = f x).card ≤ S.card*(S.card-1)) := by
  intro X K _ _ _ A h sep one small hp sz B S card
  classical
  obtain ⟨f,u,v,w⟩ := CyclicSupport.affine_maps (A:=A) sep one small hp sz S card
  refine ⟨f,u,v,?_⟩
  convert! w using 3
  all_goals first | rfl | (ext x; simp [CyclicSupport.projectedRepeats])
