import B23ShoulderGeometry

/-! Quotient-key grouping for the Chowla row pairing. -/
namespace B23ShoulderPairing

open Finset B23ShoulderRecords B23ShoulderCandidates B23ShoulderRectangle B23ShoulderGeometry
open scoped BigOperators Classical
noncomputable section

def byKey {ι : Type*} (A : Finset ι) (key : ι → ℕ) (weight : ι → ℂ) (q : ℕ) : ℂ :=
  ∑ z ∈ A.filter (fun z => key z=q), weight z

private theorem sum_byKey {ι : Type*} (A : Finset ι) (R : Finset ℕ)
    (key : ι → ℕ) (f : ι → ℂ) (g : ℕ → ℂ) (h : ∀ z ∈ A, key z ∈ R) :
    (∑ q ∈ R, byKey A key f q * g q) = ∑ z ∈ A, f z * g (key z) := by
  calc
    _ = ∑ q ∈ R, ∑ z ∈ A.filter (fun z => key z=q), f z * g (key z) := by
      apply sum_congr rfl
      intro q _
      rw [byKey,sum_mul]
      exact sum_congr rfl fun z hz => by rw [(mem_filter.mp hz).2]
    _ = _ := sum_fiberwise_of_maps_to h _

theorem left_key_fibre {α η : ℝ} {k n j q : ℕ} {P : Pattern} {g : Grid}
    (hT : P.inCutoff ⊆ P.selected) :
    ((leftAtLabel α η k n j P g).filter (fun l => l.key=q)).card ≤ q.divisors.card^3 := by
  let A := leftAtLabel α η k n j P g
  let F := A.filter (fun l => l.key=q)
  let D := q.divisors
  have hcard : F.card ≤ (D ×ˢ D ×ˢ D).card := by
    apply card_le_card_of_injOn (fun l : Left => (l.p,l.inactive,l.h))
    · intro l hl
      obtain ⟨hl,hq⟩ := mem_filter.mp (show l∈F from hl)
      obtain ⟨hkey,_,hp,hI,hh,_⟩ := leftAtLabel_support hl
      have hq₀ : q ≠ 0 := hq ▸ (show 0 < l.key from (mem_Icc.mp hkey).1).ne'
      have ha : l.a₀ ∣ q := hq ▸ dvd_mul_right _ _
      have hpD : l.p ∣ q := hq ▸ dvd_mul_left _ _
      change (l.p,l.inactive,l.h) ∈ D ×ˢ D ×ˢ D
      simp only [D,mem_product,Nat.mem_divisors]
      exact ⟨⟨hpD,hq₀⟩,⟨hI.trans ha,hq₀⟩,⟨hh.trans ha,hq₀⟩⟩
    · intro l hl r hr he
      obtain ⟨hl,hql⟩ := mem_filter.mp (show l∈F from hl)
      obtain ⟨hr,hqr⟩ := mem_filter.mp (show r∈F from hr)
      obtain ⟨hp,hI,hh⟩ := (by simpa only [Prod.mk.injEq] using he :
        l.p=r.p ∧ l.inactive=r.inactive ∧ l.h=r.h)
      have ha : l.a₀ = r.a₀ := by
        have h : l.a₀*l.p=r.a₀*r.p := hql.trans hqr.symm
        rw [hp] at h
        exact Nat.eq_of_mul_eq_mul_right (leftAtLabel_support hr).2.2.1 h
      have hdata (z : Left) (hz : z∈A) : inactiveEncoding α n P z :=
        (mem_leftPool.mp (mem_filter.mp hz).1).2.2.2.2.2.2.2.2.1
      have hc := inactiveCutoff_determined hT (hdata l hl) (hdata r hr) hI
      cases l
      cases r
      simp_all
  simpa only [F,D,card_product,pow_succ,pow_zero,one_mul,mul_assoc] using hcard

theorem right_key_fibre {dir : Direction} {α η Cβ : ℝ} {k n v : ℕ} {g : Grid} :
    ((rightAtLabel dir α η Cβ k n g).filter (fun r => r.key=v)).card ≤ v.divisors.card^2 := by
  let A := rightAtLabel dir α η Cβ k n g
  let F := A.filter (fun r => r.key=v)
  let D := v.divisors
  have hcard : F.card ≤ (D ×ˢ D).card := by
    apply card_le_card_of_injOn (fun r : Right => (r.s,r.b₀))
    · intro r hr
      obtain ⟨hr,hv⟩ := mem_filter.mp (show r∈F from hr)
      obtain ⟨hkey,_,_,_,_⟩ := rightAtLabel_support hr
      have hv₀ : v ≠ 0 := hv ▸ (Nat.zero_lt_of_lt (mem_Ioc.mp hkey).1).ne'
      have hs : r.s ∣ v := hv ▸ dvd_mul_of_dvd_left (dvd_mul_right _ _) _
      have hb : r.b₀ ∣ v := hv ▸ dvd_mul_of_dvd_left (dvd_mul_left _ _) _
      change (r.s,r.b₀) ∈ D ×ˢ D
      exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hs,hv₀⟩,Nat.mem_divisors.mpr ⟨hb,hv₀⟩⟩
    · intro l hl r hr he
      obtain ⟨hl,hvl⟩ := mem_filter.mp (show l∈F from hl)
      obtain ⟨hr,hvr⟩ := mem_filter.mp (show r∈F from hr)
      obtain ⟨hs,hb⟩ := Prod.mk.inj he
      have h : l.s*l.b₀*l.ℓ = r.s*r.b₀*r.ℓ := hvl.trans hvr.symm
      rw [hs,hb] at h
      have hℓ := Nat.eq_of_mul_eq_mul_left
        (Nat.mul_pos (rightAtLabel_support hr).2.1 (rightAtLabel_support hr).2.2.1) h
      cases l
      cases r
      simp_all
  simpa only [F,D,card_product,pow_two] using hcard

def leftRow (α η : ℝ) (k n j : ℕ) (P : Pattern) (g : Grid) (q : ℕ) : ℂ :=
  byKey (leftAtLabel α η k n j P g) Left.key (leftCoeff α n P) q

def rightRow (dir : Direction) (α η Cβ : ℝ) (k n : ℕ) (g : Grid) (v : ℕ) : ℂ :=
  byKey (rightAtLabel dir α η Cβ k n g) Right.key rightCoeff v

theorem leftRow_norm {α η : ℝ} {k n j q : ℕ} {P : Pattern} {g : Grid}
    (hT : P.inCutoff ⊆ P.selected) :
    ‖leftRow α η k n j P g q‖ ≤ Real.log (n:ℝ)*(q.divisors.card:ℝ)^3 := by
  unfold leftRow byKey
  refine (norm_sum_le _ _).trans ?_
  have h := sum_le_sum (s := (leftAtLabel α η k n j P g).filter (fun l => l.key=q))
    (fun _ hm => (leftAtLabel_support (mem_filter.mp hm).1).2.2.2.2.2)
  rw [sum_const,nsmul_eq_mul,mul_comm] at h
  exact h.trans (mul_le_mul_of_nonneg_left (by
    exact_mod_cast left_key_fibre (α := α) (η := η) (k := k) (n := n) (j := j) (q := q) (g := g) hT)
    (Real.log_natCast_nonneg n))

theorem leftRow_zero_of_large {α η : ℝ} {k n j q : ℕ} {P : Pattern} {g : Grid}
    (hq : n/2^j < q) : leftRow α η k n j P g q = 0 := by
  unfold leftRow byKey
  refine sum_eq_zero fun l hl => False.elim ?_
  obtain ⟨hl,he⟩ := mem_filter.mp hl
  exact (not_le_of_gt hq) (he ▸ (leftAtLabel_support hl).2.1)

theorem rightRow_norm {dir : Direction} {α η Cβ : ℝ} {k n v : ℕ} {g : Grid} :
    ‖rightRow dir α η Cβ k n g v‖ ≤ (Real.log (n:ℝ))^Cβ := by
  let F := (rightAtLabel dir α η Cβ k n g).filter (fun r => r.key=v)
  change ‖∑ r ∈ F, rightCoeff r‖ ≤ _
  by_cases hF : F.Nonempty
  · obtain ⟨r,hr⟩ := hF
    obtain ⟨hr,hv⟩ := mem_filter.mp hr
    have hcost : Real.log (n:ℝ)*(v.divisors.card:ℝ)^2 ≤ (Real.log (n:ℝ))^Cβ :=
      hv ▸ (rightAtLabel_support hr).2.2.2.2
    have h := sum_le_sum (s := F) (fun _ hm => (rightAtLabel_support (mem_filter.mp hm).1).2.2.2.1)
    rw [sum_const,nsmul_eq_mul,mul_comm] at h
    have hcard : (F.card:ℝ) ≤ (v.divisors.card:ℝ)^2 := by
      exact_mod_cast right_key_fibre (dir := dir) (α := α) (η := η) (Cβ := Cβ) (k := k) (n := n) (g := g)
    exact ((norm_sum_le _ _).trans h).trans
      ((mul_le_mul_of_nonneg_left hcard (Real.log_natCast_nonneg n)).trans hcost)
  · rw [not_nonempty_iff_eq_empty.mp hF,sum_empty,norm_zero]
    exact Real.rpow_nonneg (Real.log_natCast_nonneg n) _

def pairingRow (dir : Direction) (α η Cβ : ℝ) (k n j : ℕ) (P : Pattern) (g : Grid) (q : ℕ) : ℂ :=
  ∑ u ∈ activeAtLabel α k n j P, ∑ m ∈ roughAtLabel n η g,
    ∑ v ∈ (Ioc (endpoint η g.v) (endpoint η (g.v+1))).filter (fun v => n-m*v=u*q),
      ((bumpAt u j*μ m:ℝ):ℂ)*rightRow dir α η Cβ k n g v

/-- Group the signed determinant sum by the left and right keys. -/
theorem determinant_pairing (dir : Direction) (α η Cβ : ℝ) (k n j : ℕ) (P : Pattern) (g : Grid)
    (hg : Geometry n j η g) :
    (∑ t ∈ independentTuples dir α η Cβ k n j P g,
      leftCoeff α n P t.1.2 * ((bumpAt t.1.1 j * μ t.2.1 : ℝ) : ℂ) * rightCoeff t.2.2) =
      ∑ q ∈ Icc 1 n, leftRow α η k n j P g q * pairingRow dir α η Cβ k n j P g q := by
  let U := activeAtLabel α k n j P
  let M := roughAtLabel n η g
  let A := leftAtLabel α η k n j P g
  let B := rightAtLabel dir α η Cβ k n g
  let V := Ioc (endpoint η g.v) (endpoint η (g.v+1))
  let W (u m : ℕ) := ((bumpAt u j*μ m:ℝ):ℂ)
  let F (q u m v : ℕ) : ℂ := if n-m*v=u*q then W u m else 0
  have hrow (q : ℕ) : pairingRow dir α η Cβ k n j P g q =
      ∑ u ∈ U, ∑ m ∈ M, ∑ r ∈ B, rightCoeff r * F q u m r.key := by
    unfold pairingRow
    apply sum_congr rfl
    intro u _
    apply sum_congr rfl
    intro m _
    rw [sum_filter]
    calc
      _ = ∑ v ∈ V, byKey B Right.key rightCoeff v * F q u m v := by
        apply sum_congr rfl
        intro v _
        by_cases h : n-m*v=u*q
        · simp [h,F,W,rightRow,B,mul_comm]
        · simp [h,F]
      _ = _ := sum_byKey B V Right.key rightCoeff (F q u m) (fun _ hr => (rightAtLabel_support hr).1)
  have hp : (∑ q ∈ Icc 1 n, leftRow α η k n j P g q * pairingRow dir α η Cβ k n j P g q) =
      ∑ l ∈ A, leftCoeff α n P l * pairingRow dir α η Cβ k n j P g l.key :=
    sum_byKey A _ Left.key (leftCoeff α n P) (pairingRow dir α η Cβ k n j P g)
      (fun _ hl => (leftAtLabel_support hl).1)
  rw [hp]
  simp_rw [hrow,mul_sum]
  symm
  calc
    _ = ∑ l ∈ A, ∑ u ∈ U, ∑ m ∈ M, ∑ r ∈ B,
          if u*l.key+m*r.key=n then leftCoeff α n P l * W u m * rightCoeff r else 0 := by
      apply sum_congr rfl
      intro l _
      apply sum_congr rfl
      intro u _
      apply sum_congr rfl
      intro m hm
      apply sum_congr rfl
      intro r hr
      have hmv := (Nat.mul_le_mul (mem_Ioc.mp (mem_filter.mp hm).2.1).2
        (mem_Ioc.mp (rightAtLabel_support hr).1).2).trans hg.product_lt.le
      have he : n-m*r.key=u*l.key ↔ u*l.key+m*r.key=n := by omega
      by_cases h : u*l.key+m*r.key=n
      · simp only [F,he,h,ite_true]
        ring
      · simp only [F,he,h,ite_false,mul_zero]
    _ = _ := by
      unfold independentTuples
      simp only [sum_filter,sum_product,W]
      exact sum_comm

end
end B23ShoulderPairing
