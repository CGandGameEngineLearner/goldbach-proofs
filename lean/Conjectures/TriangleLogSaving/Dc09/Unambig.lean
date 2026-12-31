import Conjectures.TriangleLogSaving.Dc09.Pick

-- Uses our DC06 prime rectangles through the DC09 cell bounds.
noncomputable section
namespace Dike
open Finset Real Filter Wdg Lanes
open scoped Classical Topology
variable {K Z N D : ℕ} {X V d δ u : ℝ}

private theorem laneFacts {i M x y : ℕ} {b : Bool} (h : ((x,y),b) ∈ lanes K M i) :
    x < K^2 ∧ y < K^2 ∧ avoid K i x y := by
  obtain ⟨hm, _, ha⟩ := mem_filter.mp (mem_product.mp h).1
  obtain ⟨hx, hy⟩ := mem_product.mp hm
  exact ⟨mem_range.mp hx, mem_range.mp hy, ha⟩

private theorem blockFacts {i x y p q : ℕ} {b : Bool}
    (h : (p,q) ∈ block K Z N V d u i x y b) :
    InCell K Z V d u i x b p ∧ InCell K Z V d u (i+1) y (peer K i x y b) q :=
  mem_product.mp (mem_filter.mp h).1

private theorem noReverse {i j x y a t : ℕ} {b c : Bool}
    (ha : avoid K i x y) (hi : i+j=2*K) (hx : x+t+1=K^2) (hy : y+a+1=K^2)
    (h1 : b = !(peer K j a t c)) (h2 : peer K i x y b = !c) : False := by
  unfold avoid at ha
  unfold peer main at h1 h2
  split at h1 <;> split at h2 <;> first | omega | simp_all

theorem block_unique (g : Region K Z N D X V d δ u) {i j p q v w : ℕ}
    {c e : (ℕ × ℕ) × Bool} (hi : i ≤ 2*K) (hj : j ≤ 2*K)
    (hc : c ∈ lanes K (edgeN K δ) i) (he : e ∈ lanes K (edgeN K δ) j)
    (hp : (p,q) ∈ block K Z N V d u i c.1.1 c.1.2 c.2)
    (hv : (v,w) ∈ block K Z N V d u j e.1.1 e.1.2 e.2)
    (hm : p*q = v*w) : i = j ∧ c = e ∧ p = v ∧ q = w := by
  rcases c with ⟨⟨x,y⟩,b⟩
  rcases e with ⟨⟨a,t⟩,c⟩
  obtain ⟨hx, hy, ha⟩ := laneFacts hc
  obtain ⟨ha', ht, _⟩ := laneFacts he
  obtain ⟨hP, hQ⟩ := blockFacts hp
  obtain ⟨hV, hW⟩ := blockFacts hv
  have pp := (inside g hx hP).1
  have pv := (inside g ha' hV).1
  have pw := (inside g ht hW).1
  have hd : p ∣ v*w := hm ▸ dvd_mul_right p q
  rcases pp.dvd_mul.mp hd with h | h
  · have hpro := (Nat.prime_dvd_prime_iff_eq pp pv).mp h
    subst v
    have hq := Nat.eq_of_mul_eq_mul_left pp.pos hm
    subst w
    rcases uniqueCell g (by omega) (by omega) hx ha' hP hV with ⟨hij, hxa, hbc⟩ | ⟨hij, _⟩ <;>
      rcases uniqueCell g (by omega) (by omega) hy ht hQ hW with ⟨_, hyt, _⟩ | ⟨_, _⟩
    · exact ⟨hij, Prod.ext (Prod.ext hxa hyt) hbc, rfl, rfl⟩
    all_goals omega
  · have hpro := (Nat.prime_dvd_prime_iff_eq pp pw).mp h
    subst w
    rw [mul_comm v] at hm
    have hq := Nat.eq_of_mul_eq_mul_left pp.pos hm
    subst v
    rcases uniqueCell g (by omega) (by omega) hx ht hP hW with ⟨_, _⟩ | ⟨_, hxt, h1⟩ <;>
      rcases uniqueCell g (by omega) (by omega) hy ha' hQ hV with ⟨_, _⟩ | ⟨_, hya, h2⟩
    all_goals first | omega | exact (noReverse ha (by omega) hxt hya h1 h2).elim

theorem block_ne (g : Region K Z N D X V d δ u) {i p q : ℕ} {c : (ℕ × ℕ) × Bool}
    (hi : i ≤ 2*K) (hc : c ∈ lanes K (edgeN K δ) i)
    (hp : (p,q) ∈ block K Z N V d u i c.1.1 c.1.2 c.2) : p ≠ q := by
  rintro rfl
  rcases c with ⟨⟨x,y⟩,b⟩
  obtain ⟨hx, hy, ha⟩ := laneFacts hc
  obtain ⟨hP, hQ⟩ := blockFacts hp
  unfold avoid at ha
  rcases uniqueCell g (by omega) (by omega) hx hy hP hQ with ⟨_, _⟩ | ⟨_, _, _⟩ <;> omega

end Dike
