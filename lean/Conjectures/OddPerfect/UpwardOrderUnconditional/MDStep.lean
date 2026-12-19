import Conjectures.OddPerfect.UpwardOrderUnconditional.MDArithmetic

/-! The exact analytic assumptions used by MD, and their local consequences.
The empty prime set requires no analytic input. -/
namespace UpwardOrder.MD
open Finset
open scoped Classical
noncomputable section

def part (S : Finset ℕ) (m : ℕ) := ∏ p ∈ S, p ^ m.factorization p
def residual (S : Finset ℕ) (x y : ℕ) : ℕ :=
  let u := phiVal (idx x y) x / y
  u / part S u
def heavy (S : Finset ℕ) (x y : ℕ) : Prop :=
  ¬ fast x y ∧ L x < 1000 * L (residual S x y)

/-- Constant-free form of the upper estimate for S-parts, for large x. -/
def Single (S : Finset ℕ) (X : ℕ) : Prop :=
  ∀ x : ℕ, x.Prime → X ≤ x → ∀ d : ℕ, 1 < d → Odd d →
    1000 * L (part S (phiVal d x)) ≤ 1001 * L x

/-- The exclusion of simultaneous approximations, MD (4), above a threshold. -/
def Separate (S : Finset ℕ) (X : ℕ) : Prop :=
  ∀ x y : ℕ, x.Prime → y.Prime → X ≤ x → y ∣ cubic x →
    99 * L x ≤ 100 * L y → 100 * L y ≤ 101 * L x →
    99 * L x ≤ 100 * L (part S (cubic x)) →
    99 * L y ≤ 100 * L (part S (cubic y)) → False

theorem empty_inputs : Single ∅ 16 ∧ Separate ∅ 16 := by
  constructor
  · intro x hx _ _ _ _
    simp only [part, prod_empty]
    have : L 1 = 0 := by simp [L]
    linarith [Lpos hx.one_lt]
  · intro x _ hx _ _ _ _ _ ha _
    simp only [part, prod_empty] at ha
    have : L 1 = 0 := by simp [L]
    linarith [Lpos hx.one_lt]

theorem part_dvd (S : Finset ℕ) {m : ℕ} (hm : 0 < m) : part S m ∣ m := by
  have eq : part S m = ∏ p ∈ S ∩ m.primeFactors, p ^ m.factorization p := by
    refine (prod_subset inter_subset_left ?_).symm
    intro p hp hn
    have h : p ∉ m.primeFactors := fun h => hn (mem_inter.mpr ⟨hp,h⟩)
    rw [← Nat.support_factorization, Finsupp.mem_support_iff, not_not] at h
    rw [h,pow_zero]
  rw [eq]
  exact dvd_trans (prod_dvd_prod_of_subset _ _ (fun p => p ^ m.factorization p)
    inter_subset_right) (dvd_of_eq (Nat.prod_primeFactors_pow_factorization hm.ne').symm)

theorem part_mono (S : Finset ℕ) {m k : ℕ} (hm : 0 < m) (hk : 0 < k) (hd : m ∣ k) :
    part S m ≤ part S k := by
  have hs := (Nat.factorization_le_iff_dvd hm.ne' hk.ne').mpr hd
  refine Nat.le_of_dvd (Nat.pos_of_dvd_of_pos (part_dvd S hk) hk) ?_
  exact prod_dvd_prod_of_dvd _ _ fun p _ => pow_dvd_pow p (hs p)

theorem row_split (S : Finset ℕ) {x y : ℕ} (hy : 0 < y)
    (hp : 0 < phiVal (idx x y) x) (hd : y ∣ phiVal (idx x y) x) :
    L (phiVal (idx x y) x) ≤
      L y + L (part S (phiVal (idx x y) x)) + L (residual S x y) := by
  let m := phiVal (idx x y) x
  let u := m / y
  have he : y * u = m := Nat.mul_div_cancel' hd
  have hu : 0 < u := Nat.div_pos (Nat.le_of_dvd hp hd) hy
  have hv := part_dvd S hu
  have pos := Nat.pos_of_dvd_of_pos hv hu
  have hr : 0 < residual S x y := Nat.div_pos (Nat.le_of_dvd hu hv) pos
  have hs : part S u * residual S x y = u := Nat.mul_div_cancel' hv
  have hL := Lmono pos (part_mono S hu hp (show u ∣ m by exact ⟨y, he.symm.trans (mul_comm _ _)⟩))
  have h1 := Lmul hy hu
  have h2 := Lmul pos hr
  rw [he] at h1
  rw [hs] at h2
  change L m ≤ L y + L (part S m) + L (residual S x y)
  change L (part S u) ≤ L (part S m) at hL
  linarith

def Slow (S : Finset ℕ) (x y : ℕ) : Prop :=
  ¬ fast x y ∧ 1000 * L (residual S x y) ≤ L x

theorem slow_arithmetic {S : Finset ℕ} {X n x y : ℕ} (sing : Single S X) (hX : 16 ≤ X)
    (hx : X ≤ x) (hin : x ∈ incoming n y) (hy : y.Prime) (he : Even (n.factorization x))
    (hs : Slow S x y) :
    y ∣ cubic x ∧ 998 * L x ≤ 1000 * L y ∧ 1000 * L y ≤ 1008 * L x ∧
    991 * L x ≤ 1000 * L (part S (cubic x)) := by
  have pp := Nat.prime_of_mem_primeFactors (mem_filter.mp hin).1
  obtain ⟨hd,ho,_,hdv,_⟩ := ordered_edge hin hy he
  have h2 := phi_sq hd ho (hX.trans hx)
  have h3 : 0 < x ^ 2 := pow_pos pp.pos _
  have hsplit := row_split S hy.pos (h3.trans h2) hdv
  have hlo := Lmono h3 h2.le
  rw [Lpow] at hlo
  norm_num at hlo
  have hup := sing x pp hx _ hd ho
  obtain ⟨hf,hsmall⟩ := hs
  have hslow : 1000 * L y ≤ 1008 * L x := le_of_not_gt hf
  have hl := Lpos pp.one_lt
  have eq : idx x y = 3 := by
    by_contra h
    have d5 : 5 ≤ idx x y := by rw [Nat.odd_iff] at ho; omega
    have ht := Lmono (pow_pos pp.pos 3) (phi_big d5 ho (hX.trans hx)).le
    rw [Lpow] at ht
    norm_num at ht
    linarith
  have bot : 998 * L x ≤ 1000 * L y := by linarith
  rw [eq, phi_three] at hdv hsplit hlo
  exact ⟨hdv,bot,hslow,by linarith⟩

theorem no_adjacent {S : Finset ℕ} {X n x y z : ℕ} (sing : Single S X) (sep : Separate S X)
    (hX : 16 ≤ X) (hx : X ≤ x) (hy : X ≤ y)
    (hxy : x ∈ incoming n y) (hyz : y ∈ incoming n z) (hz : z.Prime)
    (hex : Even (n.factorization x)) (hey : Even (n.factorization y))
    (hs : Slow S x y) (ht : Slow S y z) : False := by
  have px := Nat.prime_of_mem_primeFactors (mem_filter.mp hxy).1
  have py := Nat.prime_of_mem_primeFactors (mem_filter.mp hyz).1
  obtain ⟨hd,h1,h2,h3⟩ := slow_arithmetic sing hX hx hxy py hex hs
  have h4 := (slow_arithmetic sing hX hy hyz hz hey ht).2.2.2
  have := Lpos px.one_lt
  have := Lpos py.one_lt
  exact sep x y px py hx hd (by linarith) (by linarith) (by linarith) (by linarith)

end
end UpwardOrder.MD
#print axioms UpwardOrder.MD.empty_inputs
#print axioms UpwardOrder.MD.slow_arithmetic
#print axioms UpwardOrder.MD.no_adjacent
