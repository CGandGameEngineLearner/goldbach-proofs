import Conjectures.Cuts.Refute92d1305f419496a992206c8f.Sieve
import Conjectures.Cuts.Refute92d1305f419496a992206c8f.Admit

/- Uses tiphereth-a's Gc07 DualSieve319.uniform, strong and weak,
   based on kamyururi's Gf05, for the two primes in distinct rows. -/
open Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace AsymG
open DualSieve319 (strong weak)

private def shifts (n : ℕ) : Finset ℤ :=
  let q := (↑(n / modN n) : ℤ)
  ((Icc (-q) q).image fun i => i*(modN n:ℤ)).filter fun j => 2*|j| ≤ n

private lemma mem_shifts {n x y : ℕ} (hx : x ≤ n) (hy : y ≤ n)
    (h : x % modN n = y % modN n) (hb : 2*|(x:ℤ)-y| ≤ n) :
    (x:ℤ)-y ∈ shifts n := by
  refine mem_filter.mpr ⟨mem_image.mpr ⟨(↑(x / modN n):ℤ) - ↑(y / modN n),?_,?_⟩,hb⟩
  · have h1 := Nat.div_le_div_right hx (c := modN n)
    have h2 := Nat.div_le_div_right hy (c := modN n)
    have bounds (a b c : ℕ) (ha : a ≤ c) (hb : b ≤ c) :
        (a:ℤ) - b ∈ Icc (-(c:ℤ)) (c:ℤ) := mem_Icc.mpr (by omega)
    exact bounds _ _ _ h1 h2
  · rw [sub_mul, ← Int.natCast_mul, ← Int.natCast_mul]
    have h1 := Nat.div_add_mod x (modN n)
    have h2 := Nat.div_add_mod y (modN n)
    rw [Nat.mul_comm] at h1 h2
    omega

private lemma shifts_size {n D : ℕ} (g : Room n) (h : Step n D) :
    ((shifts n).card:ℝ) ≤ 100*T n^8 := by
  let q := n / modN n
  have hq : (q:ℝ) ≤ 32*T n^8 := by
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < modN n by exact_mod_cast h.mp)
    exact le_trans (by exact_mod_cast Nat.div_mul_le_self n (modN n) :
      (q:ℝ)*modN n ≤ n) h.count
  have hc : (shifts n).card ≤ 2*q+1 := by
    refine le_trans (card_filter_le _ _) (le_trans card_image_le ?_)
    change (Icc (-(q:ℤ)) (q:ℤ)).card ≤ 2*q+1
    rw [Int.card_Icc]
    omega
  have ht := one_le_pow₀ g.t1 (n := 8)
  have hc' : ((shifts n).card:ℝ) ≤ 2*(q:ℝ)+1 := by exact_mod_cast hc
  linarith only [hc',hq,ht]

private lemma cover {n D : ℕ} (g : Room n) (h : Step n D)
    (X : Finset ℕ) (Y : ℤ → Finset ℕ)
    (hx : ∀ x ∈ X, ∃ j ∈ shifts n, x ∈ Y j)
    (hy : ∀ j ∈ shifts n, ((Y j).card:ℝ) ≤ z n 39) :
    (X.card:ℝ) ≤ z n 30 := by
  have hs : X ⊆ (shifts n).biUnion Y := fun x h₁ => mem_biUnion.mpr (hx x h₁)
  have hb := (card_le_card hs).trans card_biUnion_le
  calc
    (X.card:ℝ) ≤ ∑ j ∈ shifts n, ((Y j).card:ℝ) := by exact_mod_cast hb
    _ ≤ ∑ _j ∈ shifts n, z n 39 := sum_le_sum hy
    _ = ((shifts n).card:ℝ) * z n 39 := by simp
    _ ≤ (T n * T n^8) * z n 39 := by
      apply mul_le_mul_of_nonneg_right _ (g.zp _).le
      exact (shifts_size g h).trans (mul_le_mul_of_nonneg_right
        (by linarith only [g.big]) (by positivity))
    _ = z n 30 := by
      rw [g.zz,g.zz,← pow_succ',show 39 = 9+30 by decide,pow_add]
      have := g.tp
      field_simp
      ring

private lemma hist {n D : ℕ} (h : Step n D) {C : Finset ℕ} (hc : admissible n C)
    {x : ℕ} (hx : x ∈ C) : ∃ y ∈ B n, y % modN n = x % modN n := by
  have hp := h.mp
  have hh := hc.2.1 (x % (2*modN n)) (mem_range.mpr (Nat.mod_lt _ (by omega)))
  have hn : 0 < ((B n).filter fun y => y % (2*modN n) = x % (2*modN n)).card := by
    rw [hh]
    exact card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩
  obtain ⟨y,hy⟩ := card_pos.mp hn
  obtain ⟨hb,he⟩ := mem_filter.mp hy
  exact ⟨y,hb,Nat.ModEq.of_dvd (dvd_mul_left _ 2) he⟩

private def extra (n : ℕ) (C : Finset ℕ) (j : ℤ) :=
  ((A n ∩ C) \ B n).filter fun (x : ℕ) => ∃ y ∈ B n, (y:ℤ)-x=j

private lemma extra_info {n : ℕ} {C : Finset ℕ} (hc : admissible n C)
    {j : ℤ} {x : ℕ} (hx : x ∈ extra n C j) :
    j ≠ 0 ∧ x ≤ n ∧ strong n (x:ℤ) ∧ strong n ((x:ℤ)+(j-n)) ∧ weak n ((x:ℤ)+ -(n:ℤ)) := by
  obtain ⟨hx',y,hy,he⟩ := mem_filter.mp hx
  obtain ⟨hxs,hb⟩ := mem_sdiff.mp hx'
  obtain ⟨ha,hc'⟩ := mem_inter.mp hxs
  have hne : x ≠ y := by rintro rfl; contradiction
  have hw := hc.1.2 x hc'
  simp only [A,B,mem_filter,mem_Icc] at ha hy
  refine ⟨by omega, by omega, ?_, ?_, ?_⟩
  · rw [strong,Int.natAbs_natCast]
    exact ⟨ha.2,ha.1.2.1⟩
  · rw [strong,show (x:ℤ)+(j-n) = -((↑(n-y):ℤ)) by omega,
      Int.natAbs_neg,Int.natAbs_natCast]
    exact ⟨hy.2,by omega⟩
  · rw [weak,show (x:ℤ)+ -(n:ℤ) = -((↑(n-x):ℤ)) by omega,
      Int.natAbs_neg,Int.natAbs_natCast]
    exact hw

private lemma extra_size : ∀ᶠ n : ℕ in atTop, ∀ C : Finset ℕ, admissible n C →
    ∀ j ∈ shifts n, ((extra n C j).card:ℝ) ≤ z n 39 := by
  filter_upwards [room,DualSieve319.uniform 2 1 (by decide) (1/16) (by norm_num)]
    with n g hu
  intro C hc j hj
  rcases (extra n C j).eq_empty_or_nonempty with he|⟨x,hx⟩
  · simpa [he] using (g.zp 39).le
  have hj0 := (extra_info hc hx).1
  have hn := g.n0
  have hb := (mem_filter.mp hj).2
  obtain ⟨hl,hr⟩ := abs_le.mp (le_refl |j|)
  let t := j - n
  let w := -(n:ℤ)
  have ht : t ≠ 0 := by unfold t; omega
  have hw : w ≠ 0 := by unfold w; omega
  have hwt : w ≠ t := by unfold t w; omega
  have hlog : 0 < log n := log_pos (by exact_mod_cast (show 1 < n by omega))
  rw [z,le_div_iff₀ (by positivity),show (↑(39:ℕ):ℝ)/16 =
      (↑(2:ℕ):ℝ) + (↑(1:ℕ):ℝ)/2 - 1/16 by norm_num]
  refine hu {w,t,0} {t,0} (subset_insert _ _) ?_ (by simp [ht]) ?_ _ ?_
  · rw [card_insert_of_notMem (by simp [hw,hwt]),card_insert_of_notMem (by simp [ht])]
    simp
  · simp only [mem_insert,mem_singleton,abs_le]
    intro a ha
    unfold w t at ha
    omega
  intro u h
  obtain ⟨_,hx',hs,hs',hw'⟩ := extra_info hc h
  have hst : ∀ a ∈ ({t,0} : Finset ℤ), strong n ((u:ℤ)+a) := by
    simpa [t] using And.intro hs' hs
  refine ⟨hx',?_,hst⟩
  intro a ha
  rcases mem_insert.mp ha with rfl|ha
  · exact Or.inr hw'
  exact Or.inl (hst a ha)

theorem dust : ∀ᶠ n : ℕ in atTop, ∀ D : ℕ, Step n D →
 (((move n D).filter (bad n)).card:ℝ) ≤ z n 30 ∧
 ∀ C : Finset ℕ, admissible n C → (((A n ∩ C) \ B n).card:ℝ) ≤ z n 30 := by
  filter_upwards [room,sieve,extra_size] with n g hs he
  intro D h
  have hd := h.hi
  have hn := g.n0
  constructor
  · refine cover g h _ (fun j => (move n D).filter fun (p : ℕ) =>
      ∃ a ∈ A n, (p:ℤ)+a=n+j) ?_ ?_
    · intro p hp
      obtain ⟨hm,a,ha,hr⟩ := mem_filter.mp hp
      have hm' := hm
      have ha' := ha
      simp only [move,J,lo,hiB,A,mem_filter,mem_Icc] at hm' ha'
      refine ⟨(a:ℤ)-↑(n-p),mem_shifts (by omega) (by omega) hr.symm ?_,
        mem_filter.mpr ⟨hm,a,ha,by omega⟩⟩
      rw [mul_comm,← abs_of_nonneg (by norm_num : (0:ℤ) ≤ 2),← abs_mul,abs_le]
      omega
    intro j hj
    exact (hs.2.2 D h.pos (by omega)).2.2.2 j (mem_filter.mp hj).2
  intro C hc
  refine cover g h _ (extra n C) ?_ (he C hc)
  intro x hx
  obtain ⟨ha,hc'⟩ := mem_inter.mp (mem_sdiff.mp hx).1
  obtain ⟨y,hy,hr⟩ := hist h hc hc'
  have hy' := hy
  simp only [A,B,mem_filter,mem_Icc] at ha hy'
  refine ⟨(y:ℤ)-x,mem_shifts (by omega) (by omega) hr ?_,
    mem_filter.mpr ⟨hx,y,hy,rfl⟩⟩
  rw [mul_comm,← abs_of_nonneg (by norm_num : (0:ℤ) ≤ 2),← abs_mul,abs_le]
  omega

end AsymG
